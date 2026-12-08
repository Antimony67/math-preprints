import GKExactData
import GKPolynomialMoments
import GKWeightedHolder
import GKNormBridge
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Topology.Algebra.Polynomial

/-! A pair of explicit entire polynomials contradicts the proposed
one-variable Gryc--Kemp constant for the conjugate exponents 4/3 and 4.
All three quantities in the final comparison are Gaussian plane integrals. -/
noncomputable section
namespace GKCounterexample
open MeasureTheory Complex Finset Polynomial
open scoped ComplexConjugate Polynomial

def t : ℝ := (GKExactData.scale:ℝ)

/-- The only possible nonzero coefficients occur at degrees 0,4,8,12,16,20. -/
def g : ℂ[X] :=
  ∑ i ∈ range 21, monomial i (GKExactData.c i : ℂ)

def f : ℂ[X] := g.comp (C (t:ℂ)*X)

private theorem list_sum_range {R : Type*} [AddCommMonoid R] (n : ℕ) (h : ℕ → R) :
    ((List.range n).map h).sum = ∑ i ∈ range n, h i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem coeff_outside {i : ℕ} (h : 21 ≤ i) : GKExactData.c i=0 := by
  unfold GKExactData.c
  split_ifs with hm
  · have hn : GKExactData.weights.length ≤ i/4 := by
      change 6 ≤ i/4
      omega
    simp [List.getElem?_eq_none hn]
  · rfl

theorem g_coeff (k : ℕ) : g.coeff k = (GKExactData.c k:ℂ) := by
  unfold g
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k∈range 21
  · rw [Finset.sum_eq_single_of_mem k hk,Polynomial.coeff_monomial_same]
    intro i _ hi
    simp [Polynomial.coeff_monomial,hi]
  · have hout : 21 ≤ k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    rw [coeff_outside hout,Rat.cast_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have e : i≠k := by rintro rfl; exact hk hi
    simp [Polynomial.coeff_monomial,e]

theorem g_square_coeff (k : ℕ) :
    (g^2).coeff k=(GKExactData.conv k:ℂ) := by
  rw [pow_two,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => g.coeff i*g.coeff j),GKExactData.conv,list_sum_range]
  simp only [g_coeff]
  push_cast; rfl

theorem degree_g : g.natDegree < 21 := by
  apply Nat.lt_succ_of_le
  unfold g
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_monomial_le _).trans (by have := mem_range.mp hi; omega)

theorem degree_g_sq : (g^2).natDegree < 41 := by
  have h := degree_g
  exact lt_of_le_of_lt Polynomial.natDegree_pow_le (by omega)

theorem f_eval (z : ℂ) : f.eval z = g.eval ((t:ℂ)*z) := by
  simp [f,Polynomial.eval_comp]

theorem g_moment :
    GKPolynomialMoments.moment 21 g t = (GKExactData.A:ℝ) := by
  unfold GKPolynomialMoments.moment GKExactData.A t
  rw [list_sum_range]
  simp only [g_coeff,Complex.norm_ratCast,sq_abs]
  push_cast; rfl

theorem g_square_moment :
    GKPolynomialMoments.moment 41 (g^2) (1/2) = (GKExactData.B:ℝ) := by
  unfold GKPolynomialMoments.moment GKExactData.B
  rw [list_sum_range]
  simp only [g_square_coeff,Complex.norm_ratCast,sq_abs]
  push_cast
  apply Finset.sum_congr rfl; intro i _
  simp only [div_eq_mul_inv, one_mul, ← inv_pow]
  first | ring | (norm_num <;> ring) | (ring_nf; norm_num)

/-- Normalized Gaussian pairing, with standard circular Gaussian weight. -/
def pairingAbs (P Q : ℂ[X]) : ℝ :=
  ‖∫ z:ℂ, P.eval z * conj (Q.eval z) ∂GagatsosFockGaussianMoments.gauss‖

/-- The 4/3 power of the norm uses circular precision 2/3. -/
def powerP (P : ℂ[X]) : ℝ :=
  (2/(3*Real.pi))*∫ z:ℂ, ‖P.eval z‖^(4/3:ℝ)*Real.exp (-(2/3:ℝ)*‖z‖^2)

/-- The fourth power of the norm uses circular precision two. -/
def powerQ (P : ℂ[X]) : ℝ :=
  (2/Real.pi)*∫ z:ℂ, ‖P.eval z‖^4*Real.exp (-(2:ℝ)*‖z‖^2)

private theorem t_pos : 0<t := by norm_num [t,GKExactData.scale]
private theorem t_lt_one : t<1 := by norm_num [t,GKExactData.scale]
private theorem a_pos : 0<(GKExactData.A:ℝ) := by exact_mod_cast GKExactData.A_pos
private theorem b_pos : 0<(GKExactData.B:ℝ) := by exact_mod_cast GKExactData.B_pos

theorem pairing_exact : pairingAbs f g=(GKExactData.A:ℝ) := by
  unfold pairingAbs
  simp_rw [f_eval]
  rw [GKPolynomialMoments.pairing 21 g degree_g t,g_moment,Complex.norm_real,
    Real.norm_of_nonneg a_pos.le]

theorem fourth_exact : powerQ g=(GKExactData.B:ℝ) := by
  unfold powerQ
  rw [GKPolynomialMoments.quartic_volume 41 g degree_g_sq,g_square_moment]

theorem weighted_second :
    (t/Real.pi)*(∫ z:ℂ, ‖f.eval z‖^2*Real.exp (-t*‖z‖^2)) = (GKExactData.A:ℝ) := by
  simp_rw [f_eval]
  rw [GKPolynomialMoments.second 21 g degree_g t_pos,g_moment]

theorem weighted_second_integrable :
    Integrable (fun z:ℂ => ‖f.eval z‖^2*Real.exp (-t*‖z‖^2)) := by
  apply Integrable.of_integral_ne_zero
  intro hz
  have h := weighted_second
  rw [hz,mul_zero] at h
  exact a_pos.ne' h.symm

theorem first_integrable_and_bound :
    Integrable (fun z:ℂ => ‖f.eval z‖^(4/3:ℝ)*Real.exp (-(2/3:ℝ)*‖z‖^2)) ∧
    (powerP f)^3 ≤ 4*(GKExactData.A:ℝ)^2 / (27*(1-t)*t^2) := by
  obtain ⟨hi,he⟩ := GKWeightedHolder.weighted_holder (fun z => f.eval z)
    t_pos t_lt_one weighted_second_integrable
  rw [weighted_second] at he
  exact ⟨hi,he⟩

theorem fourth_integrable :
    Integrable (fun z:ℂ => ‖g.eval z‖^4*Real.exp (-(2:ℝ)*‖z‖^2)) := by
  apply Integrable.of_integral_ne_zero
  intro hz
  have h := fourth_exact
  unfold powerQ at h
  rw [hz,mul_zero] at h
  exact b_pos.ne' h.symm

theorem first_pos : 0<powerP f := by
  unfold powerP
  refine mul_pos (by positivity) ?_
  have hc : g.eval 0 = 3 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,g_coeff]
    norm_num [GKExactData.c,GKExactData.weights]
  have hcont : Continuous (fun z:ℂ =>
      ‖f.eval z‖^(4/3:ℝ)*Real.exp (-(2/3:ℝ)*‖z‖^2)) :=
    ((Real.continuous_rpow_const (by norm_num : 0≤(4/3:ℝ))).comp
      f.continuous.norm).mul (by fun_prop)
  apply integral_pos_of_integrable_nonneg_nonzero (x:=(0:ℂ)) hcont
    first_integrable_and_bound.1 (fun z => by positivity)
  rw [f_eval,mul_zero,hc]
  exact (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (by norm_num : (3:ℂ)≠0)) _)
    (Real.exp_pos _)).ne'

theorem fourth_power_gap :
    (13/10:ℝ)*(powerP f)^3*powerQ g < (pairingAbs f g)^4 := by
  rw [fourth_exact,pairing_exact]
  have cert : (13/10:ℝ)*4*(GKExactData.B:ℝ) <
      27*t^2*(1-t)*(GKExactData.A:ℝ)^2 := by
    unfold t
    have h := (Rat.cast_lt (K := ℝ)).2 GKExactData.margin
    push_cast at h
    exact h
  have H : 0 < 27*(1-t)*t^2 := by
    have := t_pos
    have := sub_pos.mpr t_lt_one
    positivity
  calc
    _ ≤ (13/10:ℝ)*(4*(GKExactData.A:ℝ)^2/(27*(1-t)*t^2))*(GKExactData.B:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left first_integrable_and_bound.2
        (by norm_num)) b_pos.le
    _ = ((13/10:ℝ)*4*(GKExactData.B:ℝ)*(GKExactData.A:ℝ)^2)/(27*(1-t)*t^2) := by ring
    _ < _ := by
      apply (div_lt_iff₀ H).2
      refine (mul_lt_mul_of_pos_right cert (sq_pos_of_pos a_pos)).trans_eq ?_
      ring

/-- The actual finite polynomial pair strictly exceeds the conjectured
one-dimensional Segal--Bargmann duality constant. -/
theorem counterexample :
    Real.sqrt GKNormBridge.fourThirdsConstant * (powerP f)^(3/4:ℝ) *
      (powerQ g)^(1/4:ℝ) < pairingAbs f g :=
  GKNormBridge.strict_norm_sqrt _ _ _ (norm_nonneg _) first_pos (fourth_exact.symm ▸ b_pos)
    fourth_power_gap

theorem conjectured_bound_false :
    ¬ GKNormBridge.classicalBound pairingAbs powerP powerQ := by
  intro H
  exact (not_le_of_gt counterexample) (H f g)

#print axioms counterexample
#print axioms conjectured_bound_false
end GKCounterexample
