import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The symplectic Fourier transform on the cyclic Weyl phase space.
The vectors below are the columns in a Gram factorization of a positive
operator. Neither linear independence nor a unit trace is assumed. -/
noncomputable section
namespace AbrikosovFiniteWeights
open Complex Finset AddChar ZMod
open scoped ComplexConjugate
variable {N : ℕ} [NeZero N]

private abbrev V (N : ℕ) := ZMod N → ℂ
private def fromCircle : AddChar UnitAddCircle Circle where
  toFun := AddCircle.toCircle
  map_zero_eq_one' := AddCircle.toCircle_zero
  map_add_eq_mul' := AddCircle.toCircle_add

private def circlePhase : AddChar (ZMod N) Circle :=
  fromCircle.compAddMonoidHom ZMod.toAddCircle

/-- The standard character obtained by sending t mod N to t/N mod 1
and then mapping the additive unit circle to the complex unit circle. -/
def character : AddChar (ZMod N) ℂ := Circle.coeHom.compAddChar circlePhase

private abbrev phase (t : ZMod N) : ℂ := character t

private lemma phase_add (s t : ZMod N) : phase (s+t)=phase s*phase t :=
  character.map_add_eq_mul s t

private lemma phase_conj (t : ZMod N) : conj (phase t) = phase (-t) := by
  change conj ((circlePhase t : Circle) : ℂ) = ((circlePhase (-t) : Circle) : ℂ)
  rw [← Circle.coe_inv_eq_conj,AddChar.map_neg_eq_inv]

theorem character_injective : Function.Injective (fun t : ZMod N => character t) := by
  intro s t he
  have hc : circlePhase s = circlePhase t := Subtype.coe_injective he
  exact ((AddCircle.injective_toCircle (one_ne_zero : (1:ℝ)≠0)).comp
    (ZMod.toAddCircle_injective N)) hc

private lemma sum_translate_one (g : ZMod N → ℂ) :
    (∑ k : ZMod N, g (1+k)) = ∑ k, g k :=
  Equiv.sum_comp (Equiv.addLeft (1 : ZMod N)) g

set_option maxHeartbeats 900000 in
private lemma orthogonal (t : ZMod N) :
    (∑ k : ZMod N, phase (t*k)) = if t=0 then (N:ℂ) else 0 := by
  split_ifs with h
  · simp only [h,zero_mul,phase,AddChar.map_zero_eq_one,sum_const,card_univ,ZMod.card,
      nsmul_eq_mul,mul_one]
  · let f (k : ZMod N) : ℂ := phase (t*k)
    let S : ℂ := ∑ k : ZMod N, f k
    have fk (k : ZMod N) : f (1+k) = phase t * f k := by
      change phase (t*(1+k)) = phase t * phase (t*k)
      rw [mul_add, mul_one, phase_add]
    have shift := sum_translate_one f
    simp only [fk, ← Finset.mul_sum] at shift
    have he : phase t*S=S := shift
    change S=0
    by_contra hn
    apply h
    apply character_injective
    exact ((mul_eq_right₀ hn).mp he).trans character.map_zero_eq_one.symm

private def wave (f : V N) (k : ZMod N) : ℂ := ∑ t, f t*phase (t*k)

/-- Matrix coefficient of modulation by k after translation by x. -/
def weyl (u v : ZMod N→ℂ) (x k : ZMod N) : ℂ :=
  wave (fun t => conj (u t)*v (t+x)) k

/-- The normalization is the inverse square root of the phase group order.
The displayed sum in transform_formula fixes the Fourier sign. -/
def transform (F : ZMod N→ZMod N→ℂ) (y l : ZMod N) : ℂ :=
  (N:ℂ)⁻¹ * wave (fun x => wave (F x) y) (-l)

theorem transform_formula (F : ZMod N→ZMod N→ℂ) (y l : ZMod N) :
    transform F y l=(N:ℂ)⁻¹*∑ x,∑ k,F x k*character (k*y-x*l) := by
  unfold transform wave
  congr 1
  apply sum_congr rfl; intro x _
  rw [Finset.sum_mul]
  apply sum_congr rfl; intro k _
  rw [mul_assoc,← phase_add]
  congr 2
  ring

private theorem wave_sum {I : Type*} [Fintype I] (f : I→V N) (k : ZMod N) :
    wave (fun t => ∑ i,f i t) k=∑ i,wave (f i) k := by
  simp only [wave,Finset.sum_mul]
  exact Finset.sum_comm

private theorem wave_const_mul (c : ℂ) (f : V N) (k : ZMod N) :
    wave (fun t => c*f t) k=c*wave f k := by
  simp only [wave,Finset.mul_sum,mul_assoc]

theorem transform_sum {I : Type*} [Fintype I]
    (f : I→ZMod N→ZMod N→ℂ) (y l : ZMod N) :
    transform (fun x k => ∑ i,f i x k) y l=∑ i,transform (f i) y l := by
  simp only [transform,wave_sum,Finset.mul_sum]

private lemma wave_pair_expand (f g : V N) (k y : ZMod N) :
    (wave f k*conj (wave g k))*phase (k*y) =
      ∑ t,∑ s,(f t*conj (g s))*phase ((t-s+y)*k) := by
  unfold wave
  rw [map_sum,Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl; intro t _
  rw [Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl; intro s _
  rw [map_mul,phase_conj]
  have e : (phase (t*k)*phase (-(s*k)))*phase (k*y)=phase ((t-s+y)*k) := by
    rw [←phase_add,←phase_add]
    congr 1
    ring
  linear_combination (f t*conj (g s))*e

private theorem correlation (f g : V N) (y : ZMod N) :
    wave (fun k => wave f k*conj (wave g k)) y =
      (N:ℂ)*∑ t, f t*conj (g (t+y)) := by
  change (∑ k,(wave f k*conj (wave g k))*phase (k*y))=_
  simp_rw [wave_pair_expand]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply sum_congr rfl; intro t _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,orthogonal]
  rw [Finset.sum_eq_single_of_mem (t+y) (Finset.mem_univ _)]
  · rw [ite_eq_left (show t-(t+y)+y=0 by ring),mul_comm]
  · intro s _ hs
    have nz : t-s+y≠0 := by
      intro hz
      apply hs
      linear_combination -hz
    rw [ite_eq_right nz,mul_zero]

private theorem inverse_correlation (f g : V N) (l : ZMod N) :
    wave (fun x => ∑ t, f t*conj (g (t+x))) (-l) =
      wave f l*conj (wave g l) := by
  change (∑ x,(∑ t,f t*conj (g (t+x)))*phase (x*(-l)))=_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold wave
  rw [Finset.sum_mul]
  apply sum_congr rfl; intro t _
  let H (z : ZMod N) := conj (g z*phase (z*l))
  have shift : (∑ x : ZMod N,H (t+x))=∑ z,H z :=
    Equiv.sum_comp (Equiv.addLeft t) H
  rw [map_sum]
  change (∑ x,(f t*conj (g (t+x)))*phase (x*(-l)))= (f t*phase (t*l))*(∑z,H z)
  rw [←shift,Finset.mul_sum]
  apply sum_congr rfl; intro x _
  have e : phase (t*l)*phase (-((t+x)*l))=phase (x*(-l)) := by
    rw [←phase_add]
    congr 1
    ring
  simp only [H,map_mul,phase_conj]
  linear_combination -(f t*conj (g (t+x)))*e

/-- The polarized four-vector identity interchanges the two middle
indices. Specializing the vectors and summing gives the two rank-r weights. -/
theorem polarized (u v w h : ZMod N→ℂ) (y l : ZMod N) :
    transform (fun x k => weyl u v x k*conj (weyl w h x k)) y l =
      weyl u w y l*conj (weyl v h y l) := by
  let F (t:ZMod N) := conj (u t)*w (t+y)
  let G (t:ZMod N) := conj (v t)*h (t+y)
  have step (x:ZMod N) :
      wave (fun k => weyl u v x k*conj (weyl w h x k)) y =
        (N:ℂ)*∑ t,F t*conj (G (t+x)) := by
    unfold weyl
    rw [correlation]
    congr 1
    apply sum_congr rfl; intro t _
    have ar : t+y+x=t+x+y := by abel
    simp only [F,G,map_mul,Complex.conj_conj,ar]
    ring
  unfold transform
  simp_rw [step]
  rw [wave_const_mul,inv_mul_cancel_left₀ (NeZero.ne (N:ℂ)),inverse_correlation]
  rfl

variable {I : Type*} [Fintype I]

/-- |tr(ρ W)|² for ρ equal to the sum of outer products of the v_i. -/
def A (v : I→ZMod N→ℂ) (x k : ZMod N) : ℝ := ‖∑ i,weyl (v i) (v i) x k‖^2

/-- tr(ρ W ρ W*) written as a sum of squared matrix coefficients. -/
def B (v : I→ZMod N→ℂ) (x k : ZMod N) : ℝ := ∑ i,∑ j,‖weyl (v i) (v j) x k‖^2

theorem A_nonnegative (v : I→ZMod N→ℂ) (x k : ZMod N) : 0≤A v x k := sq_nonneg _
theorem B_nonnegative (v : I→ZMod N→ℂ) (x k : ZMod N) : 0≤B v x k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private lemma cast_sq (z:ℂ) : (↑(‖z‖^2):ℂ)=z*conj z := by
  rw [Complex.ofReal_pow,Complex.mul_conj']

private lemma A_expand (v : I→ZMod N→ℂ) (x k : ZMod N) :
    (A v x k:ℂ)=∑ i,∑ j,weyl (v i) (v i) x k*conj (weyl (v j) (v j) x k) := by
  unfold A
  rw [cast_sq,map_sum,Finset.sum_mul]
  apply sum_congr rfl; intro i _
  rw [Finset.mul_sum]

private lemma B_expand (v : I→ZMod N→ℂ) (x k : ZMod N) :
    (B v x k:ℂ)=∑ i,∑ j,weyl (v i) (v j) x k*conj (weyl (v i) (v j) x k) := by
  simp only [B,Complex.ofReal_sum,cast_sq]

theorem transform_A (v : I→ZMod N→ℂ) (y l : ZMod N) :
    transform (fun x k => (A v x k:ℂ)) y l = (B v y l:ℂ) := by
  simp_rw [A_expand,B_expand,transform_sum,polarized]

theorem transform_B (v : I→ZMod N→ℂ) (y l : ZMod N) :
    transform (fun x k => (B v x k:ℂ)) y l = (A v y l:ℂ) := by
  simp_rw [A_expand,B_expand,transform_sum,polarized]

def mass (v : ZMod N→ℂ) : ℝ := ∑ t,‖v t‖^2

private theorem self_at_origin (v : ZMod N→ℂ) : weyl v v 0 0=(mass v:ℂ) := by
  simp only [weyl,wave,add_zero,mul_zero,phase,AddChar.map_zero_eq_one,mul_one,mass,
    Complex.ofReal_sum,Complex.ofReal_pow,Complex.conj_mul']

theorem A_origin (v : I→ZMod N→ℂ) : A v 0 0=(∑ i,mass (v i))^2 := by
  simp only [A,self_at_origin,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem B_origin (v : I→ZMod N→ℂ) :
    B v 0 0=∑ i,∑ j,‖∑ t,conj (v i t)*v j t‖^2 := by
  simp only [B,weyl,wave,add_zero,mul_zero,phase,AddChar.map_zero_eq_one,mul_one]

/-- At unit trace this gives the finite rank bound B(0) ≥ 1 / card(I). -/
theorem rank_bound (v : I→ZMod N→ℂ) : A v 0 0≤(Fintype.card I:ℝ)*B v 0 0 := by
  classical
  rw [A_origin]
  refine (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i => mass (v i))).trans ?_
  simp only [card_univ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold B
  apply sum_le_sum; intro i _
  have h := Finset.single_le_sum (s:=univ) (f:=fun j => ‖weyl (v i) (v j) 0 0‖^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  simpa only [self_at_origin,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h

open scoped Matrix

/-- Rows are indexed by the sample coordinate and columns by the components. -/
def columns (v : I→ZMod N→ℂ) : Matrix (ZMod N) I ℂ := fun t i => v i t

def displacement (x k : ZMod N) : Matrix (ZMod N) (ZMod N) ℂ :=
  fun s t => if t=s+x then phase (s*k) else 0

def density (v : I→ZMod N→ℂ) : Matrix (ZMod N) (ZMod N) ℂ :=
  columns v * (columns v)ᴴ

theorem compression_entry (v : I→ZMod N→ℂ) (x k : ZMod N) (i j : I) :
    ((columns v)ᴴ * (displacement x k * columns v)) i j = weyl (v i) (v j) x k := by
  classical
  have row (t : ZMod N) : (displacement x k * columns v) t j=phase (t*k)*v j (t+x) := by
    rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (t+x) (mem_univ _)]
    · simp [displacement,columns]
    · intro u _ hu; simp [displacement,hu]
  rw [Matrix.mul_apply]
  unfold weyl wave
  apply sum_congr rfl; intro t _
  rw [row,Matrix.conjTranspose_apply,Complex.star_def]
  change conj (v i t)*(phase (t*k)*v j (t+x))=_
  ring

/-- Trace form of the first weight for the actual cyclic Weyl matrix. -/
theorem trace_A (v : I→ZMod N→ℂ) (x k : ZMod N) :
    ‖(density v * displacement x k).trace‖^2=A v x k := by
  let V:=columns v
  let W:=displacement x k
  have rot : (Vᴴ*(W*V)).trace=(density v*W).trace := by
    rw [Matrix.trace_mul_cycle',density]
    simp only [V,Matrix.mul_assoc]
  change ‖(density v * W).trace‖^2=_
  rw [←rot,Matrix.trace]
  simp only [Matrix.diag_apply,V,W,compression_entry,A]

/-- Trace form of the second weight for the same positive Gram operator. -/
theorem trace_B (v : I→ZMod N→ℂ) (x k : ZMod N) :
    (density v * displacement x k * density v * (displacement x k)ᴴ).trace=(B v x k:ℂ) := by
  let V:=columns v
  let W:=displacement x k
  let M:=Vᴴ*(W*V)
  have rot : (density v * W * density v * Wᴴ).trace=(M*Mᴴ).trace := by
    change (V*Vᴴ*W*(V*Vᴴ)*Wᴴ).trace=_
    calc
      _ = (V*(Vᴴ*(W*(V*(Vᴴ*Wᴴ))))).trace := by simp only [Matrix.mul_assoc]
      _ = ((Vᴴ*(W*(V*(Vᴴ*Wᴴ))))*V).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [M,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  change (density v*W*density v*Wᴴ).trace=_
  rw [rot,Matrix.trace,B_expand]
  apply sum_congr rfl; intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  apply sum_congr rfl; intro j _
  simp only [Matrix.conjTranspose_apply,Complex.star_def,M,V,W,compression_entry]

#print axioms trace_A
#print axioms trace_B
#print axioms transform_A
#print axioms transform_B
#print axioms rank_bound
end AbrikosovFiniteWeights
