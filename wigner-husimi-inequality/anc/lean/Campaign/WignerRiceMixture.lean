import Campaign.WignerComplexGaussianMoments
import Campaign.WignerRiceCoefficients
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Angular diagonalization of a tilted planar Gaussian and its radial Rice moments. -/
noncomputable section
namespace WignerRiceMixture
open Complex MeasureTheory Finset Filter
open scoped ComplexConjugate Topology

private def term (w : ℂ) (k : ℕ) := w^k/k.factorial

private theorem exp_sum (z : ℂ) : HasSum (term z) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp z

private theorem abs_sum (z : ℂ) : HasSum (fun k => ‖term z k‖) (Real.exp ‖z‖) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa [term,norm_div,norm_pow] using NormedSpace.expSeries_div_hasSum_exp ‖z‖

private theorem paired (z : ℂ) :
    HasSum (fun p : ℕ×ℕ => term z p.1 * term (star z) p.2) (Complex.ofReal (Real.exp (2*z.re))) := by
  have h := (exp_sum z).mul (exp_sum (star z)) (summable_mul_of_summable_norm
    (abs_sum z).summable (abs_sum (star z)).summable)
  rw [←Complex.exp_add, Complex.star_def,Complex.add_conj,←Complex.ofReal_exp] at h
  exact h

private theorem abs_paired (z : ℂ) :
    HasSum (fun p : ℕ×ℕ => ‖term z p.1‖*‖term (star z) p.2‖) (Real.exp (2*‖z‖)) := by
  have a := abs_sum z
  have b := abs_sum (star z)
  have h := a.mul b (a.summable.mul_of_nonneg b.summable (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  simpa only [norm_star,←Real.exp_add,←two_mul] using h

private theorem off_diag (g : ℝ→ℝ) (a : ℂ) (m n : ℕ) (hmn : m≠n) :
    (∫ z : ℂ, (g ‖z‖:ℂ) * (term (a*z) m * term (star (a*z)) n)) = 0 := by
  let N := m+n+1
  have hN : N≠0 := by dsimp only [N]; omega
  let w := Complex.exp (2*Real.pi*I/N)
  have prim : IsPrimitiveRoot w N := Complex.isPrimitiveRoot_exp N hN
  have hw := prim.norm'_eq_one hN
  let θ : Circle := ⟨w,by simpa [Submonoid.unitSphere] using hw⟩
  let F := fun z : ℂ => (g ‖z‖:ℂ) * (term (a*z) m * term (star (a*z)) n)
  let C := w^m * (star w)^n
  have rot (z : ℂ) : F (rotation θ z) = C*F z := by
    simp only [F,C,term,rotation_apply,show (θ:ℂ)=w from rfl,norm_mul,hw,one_mul,mul_pow,star_mul']
    ring
  have fixed := (rotation θ).measurePreserving.integral_comp
    (rotation θ).toHomeomorph.measurableEmbedding F
  simp_rw [rot] at fixed
  rw [integral_const_mul] at fixed
  have bad : C≠1 := by
    intro he
    have unit : star w*w=1 := by rw [Complex.star_def,Complex.conj_mul',hw]; norm_num
    have eq : w^m=w^n := by
      calc
        _ = (w^m*(star w)^n)*w^n := by rw [mul_assoc,←mul_pow,unit,one_pow,mul_one]
        _ = _ := by change C*w^n=w^n; rw [he,one_mul]
    exact hmn (prim.pow_inj (by dsimp only [N]; omega) (by dsimp only [N]; omega) eq)
  change (∫ z, F z) = 0
  exact (mul_eq_zero.mp (show (C-1)*(∫ z, F z)=0 by rw [sub_mul,fixed,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr bad)

/-- A radial weight admits an exact power series after a linear exponential tilt.
The sole domination condition is its absolute exponential moment. -/
theorem radial_tilt (g : ℝ → ℝ) (hg : Continuous g) (a : ℂ)
    (hi : Integrable (fun z : ℂ => |g ‖z‖| * Real.exp (2*‖a*z‖))) :
    HasSum (fun k : ℕ => (‖a‖^k/k.factorial)^2 * ∫ z : ℂ, g ‖z‖ * ‖z‖^(2*k))
      (∫ z : ℂ, g ‖z‖ * Real.exp (2*(a*z).re)) := by
  let F := fun (p : ℕ×ℕ) (z : ℂ) => (g ‖z‖:ℂ) * (term (a*z) p.1 * term (star (a*z)) p.2)
  let B := fun (p : ℕ×ℕ) (z : ℂ) => |g ‖z‖| * (‖term (a*z) p.1‖*‖term (star (a*z)) p.2‖)
  have hb (z : ℂ) : HasSum (fun p => B p z) (|g ‖z‖| *Real.exp (2*‖a*z‖)) :=
    (abs_paired (a*z)).mul_left _
  have h := hasSum_integral_of_dominated_convergence (F:=F) (μ:=volume) B
    (fun p => by dsimp [F,term]; fun_prop)
    (fun p => ae_of_all _ (fun z => by simp [F,B,Real.norm_eq_abs]))
    (ae_of_all _ (fun z => (hb z).summable))
    (by simpa only [fun z => (hb z).tsum_eq] using hi)
    (ae_of_all _ (fun z => (paired (a*z)).mul_left (Complex.ofReal (g ‖z‖))))
  let u := fun k : ℕ => (k,k)
  have hinj : Function.Injective u := fun _ _ e => congrArg Prod.fst e
  have hd := (hinj.hasSum_iff (f:=fun p => ∫ z, F p z) (fun p hp =>
    off_diag g a p.1 p.2 (fun e => hp ⟨p.1,Prod.ext rfl e⟩))).mpr h
  have term_diag (k : ℕ) (z : ℂ) :
      F (u k) z = Complex.ofReal ((‖a‖^k/k.factorial)^2*(g ‖z‖ * ‖z‖^(2*k))) := by
    have conjt : term (star (a*z)) k = conj (term (a*z) k) := by simp [term]
    change (g ‖z‖:ℂ)*(term (a*z) k * term (star (a*z)) k) = _
    rw [conjt,Complex.mul_conj',←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_inj]
    simp only [term,norm_div,norm_pow,norm_mul,Complex.norm_natCast,mul_pow]
    ring
  have eq (k : ℕ) : (∫ z, F (u k) z) =
      Complex.ofReal ((‖a‖^k/k.factorial)^2*(∫ z : ℂ, g ‖z‖*‖z‖^(2*k))) := by
    simp_rw [term_diag,integral_complex_ofReal,integral_const_mul]
  have H : HasSum (fun k : ℕ => Complex.ofReal ((‖a‖^k/k.factorial)^2*(∫ z : ℂ, g ‖z‖*‖z‖^(2*k))))
      (Complex.ofReal (∫ z : ℂ, g ‖z‖ * Real.exp (2*(a*z).re))) := by
    simpa only [Function.comp_def,eq,←ofReal_mul,integral_complex_ofReal] using hd
  exact Complex.hasSum_ofReal.mp H


open Set
/-- The squared radius sends planar Lebesgue measure to π times Lebesgue
measure on the positive half-line. -/
theorem radial_integral (h : ℝ→ℝ) :
    (∫ z : ℂ, h (‖z‖^2)) = Real.pi * ∫ s in Ioi 0, h s := by
  rw [←Complex.integral_comp_polarCoord_symm,polarCoord_target]
  simp only [Complex.norm_polarCoord_symm,sq_abs,smul_eq_mul]
  have e := setIntegral_prod_mul (fun r : ℝ => r*h (r^2)) (fun _ : ℝ => (1:ℝ))
    (Ioi 0) (Ioo (-Real.pi) Real.pi) (μ:=volume) (ν:=volume)
  simp only [mul_one,←Measure.volume_eq_prod] at e
  rw [e]
  simp only [integral_const,measureReal_restrict_apply MeasurableSet.univ,univ_inter,
    Real.volume_real_Ioo_of_le (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_pos]),smul_eq_mul,mul_one]
  have sub := integral_comp_rpow_Ioi_of_pos (g:=h) (p:=2) (by norm_num)
  norm_num only [Real.rpow_two,smul_eq_mul,show (2:ℝ)-1=1 by norm_num,Real.rpow_one] at sub
  simp only [mul_assoc,integral_const_mul] at sub
  rw [←sub]; ring

/-- Mean against a unit circular complex Gaussian with arbitrary center. -/
def gaussian (a : ℂ) (h : ℝ→ℝ) : ℝ :=
  (∫ z : ℂ, h (‖z‖^2)*Real.exp (-‖z-a‖^2))/Real.pi

/-- Expectation against the unit-rate gamma law of integral shape k+1. -/
def gammaMean (h : ℝ→ℝ) (k : ℕ) : ℝ :=
  (∫ s in Ioi 0, h s*Real.exp (-s)*s^k)/k.factorial

private theorem envelope (a : ℂ) (h : ℝ→ℝ) (hc : Continuous h) (C : ℝ) (hC : 0≤C)
    (hb : ∀ s, 0≤s → |h s|≤ C*(1+s)) :
    Integrable (fun z : ℂ => |h (‖z‖^2)*Real.exp (-‖z‖^2)| * Real.exp (2*‖conj a*z‖)) := by
  have int (k : ℕ) : Integrable (fun z : ℂ => ‖z‖^k * Real.exp (-(1/2:ℝ)*‖z‖^2)) := by
    have e := Complex.integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=(k:ℝ)) (b:=1/2)
      (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num)
    apply Integrable.of_integral_ne_zero
    simp only [Real.rpow_natCast,Real.rpow_two] at e
    rw [e]
    exact (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))).ne'
  have ih := (((int 0).add (int 2)).const_mul (C*Real.exp (2*‖a‖^2)))
  apply ih.mono' (by fun_prop)
  filter_upwards with z
  simp only [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_pos (Real.exp_pos _),Pi.add_apply,pow_zero,one_mul]
  rw [norm_mul,Complex.norm_conj]
  have hE : Real.exp (-‖z‖^2)*Real.exp (2*(‖a‖*‖z‖)) ≤ Real.exp (2*‖a‖^2)*Real.exp (-(1/2:ℝ)*‖z‖^2) := by
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]; nlinarith [sq_nonneg (‖z‖-2*‖a‖)]
  have bd := mul_le_mul (hb (‖z‖^2) (sq_nonneg _)) hE (by positivity) (by positivity)
  linarith only [bd]

/-- The exact Poisson–gamma mixture law for the squared radius of a
translated planar Gaussian, tested against continuous functions of at most
linear growth in the squared radius. -/
theorem gaussian_mixture (a : ℂ) (h : ℝ→ℝ) (hc : Continuous h) (C : ℝ) (hC : 0≤C)
    (hb : ∀ s, 0≤s → |h s|≤C*(1+s)) :
    HasSum (fun k : ℕ => (‖a‖^2)^k/k.factorial*gammaMean h k)
      (Real.exp (‖a‖^2)*gaussian a h) := by
  let g : ℝ→ℝ := fun r => h (r^2)*Real.exp (-r^2)
  have H := (radial_tilt g (by dsimp [g]; fun_prop) (conj a) (envelope a h hc C hC hb)).div_const Real.pi
  have d (k : ℕ) : ((‖conj a‖^k/k.factorial)^2 *
      (∫ z : ℂ, g ‖z‖ * ‖z‖^(2*k)))/Real.pi = (‖a‖^2)^k/k.factorial*gammaMean h k := by
    dsimp [g,gammaMean]
    simp only [pow_mul,Complex.norm_conj]
    rw [radial_integral (fun s => h s*Real.exp (-s)*s^k)]
    field_simp [Real.pi_ne_zero,Nat.factorial_ne_zero]
    ring
  have he (z : ℂ) : g ‖z‖ * Real.exp (2*(conj a*z).re) =
      Real.exp (‖a‖^2)*(h (‖z‖^2)*Real.exp (-‖z-a‖^2)) := by
    dsimp [g]
    rw [mul_assoc,mul_left_comm (Real.exp _) (h _),←Real.exp_add,←Real.exp_add]
    congr 2
    rw [←Complex.normSq_eq_norm_sq (z-a),Complex.normSq_sub,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
      mul_comm (conj a) z]
    ring
  simpa only [d,he,integral_const_mul,mul_div_assoc,gaussian] using H

#print axioms gaussian_mixture
end WignerRiceMixture
