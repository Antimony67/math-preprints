import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The fourth Hirota differential on entire functions of one complex
variable. All derivatives are mathlib complex derivatives. The exponential
translation below is in the unit-flux symmetric gauge. -/
noncomputable section
namespace AbrikosovHirota
open Complex Filter Finset
open scoped Topology ComplexConjugate ContDiff

def H (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  F z * iteratedDeriv 4 F z - 4 * iteratedDeriv 1 F z * iteratedDeriv 3 F z +
    3 * (iteratedDeriv 2 F z)^2

def symmetricProduct (F : ℂ → ℂ) (z t : ℂ) : ℂ := F (z+t)*F (z-t)

/-- The fourth complex derivative of the symmetric two-point product at
zero is twice the Hirota differential at its center. -/
theorem symmetric_fourth (F : ℂ → ℂ) (hF : Differentiable ℂ F) (z : ℂ) :
    iteratedDeriv 4 (symmetricProduct F z) 0 = 2 * H F z := by
  have hc : ContDiff ℂ 4 F := hF.contDiff
  have hp : ContDiff ℂ 4 (fun t : ℂ => F (z+t)) :=
    hc.comp (contDiff_const.add contDiff_id)
  have hm : ContDiff ℂ 4 (fun t : ℂ => F (z-t)) :=
    hc.comp (contDiff_const.sub contDiff_id)
  change iteratedDeriv 4 ((fun t : ℂ => F (z+t)) * (fun t : ℂ => F (z-t))) 0=_
  rw [iteratedDeriv_mul hp.contDiffAt hm.contDiffAt]
  norm_num [H,Finset.sum_range_succ,Nat.choose,iteratedDeriv_comp_const_add,
    iteratedDeriv_comp_const_sub,iteratedDeriv_zero,smul_eq_mul] <;> ring

/-- A linear exponential multiplier followed by a translation of the input. -/
def tilt (F : ℂ → ℂ) (a b c z : ℂ) : ℂ := Complex.exp (a*z+b)*F (c+z)

private theorem symmetric_tilt (F : ℂ → ℂ) (a b c z : ℂ) :
    symmetricProduct (tilt F a b c) z =
      fun t => Complex.exp (2*(a*z+b))*symmetricProduct F (c+z) t := by
  funext t
  have he : Complex.exp (a*(z+t)+b)*Complex.exp (a*(z-t)+b)=
      Complex.exp (2*(a*z+b)) := by
    rw [←Complex.exp_add]
    congr 1
    ring
  simp only [symmetricProduct,tilt,
    show c+(z+t)=(c+z)+t by ring,show c+(z-t)=(c+z)-t by ring]
  linear_combination (F ((c+z)+t)*F ((c+z)-t))*he

theorem tilt_covariance (F : ℂ → ℂ) (hF : Differentiable ℂ F) (a b c z : ℂ) :
    H (tilt F a b c) z = Complex.exp (2*(a*z+b))*H F (c+z) := by
  have hT : Differentiable ℂ (tilt F a b c) := by unfold tilt; fun_prop
  have e := symmetric_fourth (tilt F a b c) hT z
  rw [symmetric_tilt,iteratedDeriv_const_mul_field,symmetric_fourth F hF] at e
  linear_combination -e / 2

def magneticTranslate (F : ℂ → ℂ) (c : ℂ) : ℂ → ℂ :=
  tilt F (-(Real.pi:ℂ)*conj c) (-((Real.pi*‖c‖^2/2:ℝ):ℂ)) c

/-- Covariance in the symmetric gauge with unit flux per unit area. -/
theorem magnetic_covariance (F : ℂ → ℂ) (hF : Differentiable ℂ F) (c z : ℂ) :
    H (magneticTranslate F c) z =
      Complex.exp (2*((-(Real.pi:ℂ)*conj c)*z-((Real.pi*‖c‖^2/2:ℝ):ℂ)))*
        H F (c+z) := by
  simpa only [magneticTranslate,sub_eq_add_neg] using
    tilt_covariance F hF (-(Real.pi:ℂ)*conj c) (-((Real.pi*‖c‖^2/2:ℝ):ℂ)) c z

/-- Complex dilations, in particular rotations, give weight four. -/
theorem dilation_covariance (F : ℂ → ℂ) (hF : Differentiable ℂ F) (a z : ℂ) :
    H (fun w => F (a*w)) z = a^4 * H F (a*z) := by
  have scale (k : ℕ) : iteratedDeriv k (fun w => F (a*w)) =
      fun w => a^k*iteratedDeriv k F (a*w) :=
    iteratedDeriv_comp_const_mul hF.contDiff a
  simp only [H,scale]
  ring

/-- These normalized derivatives will only be differentiated away from zeros. -/
def ratio (k : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ := iteratedDeriv k F z / F z

private theorem hasDerivAt_iterated (k : ℕ) (F : ℂ → ℂ) (hF : Differentiable ℂ F) (z : ℂ) :
    HasDerivAt (iteratedDeriv k F) (iteratedDeriv (k+1) F z) z := by
  rw [iteratedDeriv_succ]
  exact ((ContDiff.differentiable_iteratedDeriv' k hF.contDiff) z).hasDerivAt

private theorem hasDerivAt_ratio (k : ℕ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    {z : ℂ} (hz : F z≠0) :
    HasDerivAt (ratio k F) (ratio (k+1) F z-ratio k F z*ratio 1 F z) z := by
  have d := (hasDerivAt_iterated k F hF z).fun_div (hF z).hasDerivAt hz
  unfold ratio
  convert d using 1 <;> simp only [iteratedDeriv_one] <;> field_simp [hz] <;> ring

def potential (F : ℂ → ℂ) (z : ℂ) : ℂ := (ratio 1 F z)^2-ratio 2 F z

private def slope (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  3*(ratio 1 F z*ratio 2 F z)-2*(ratio 1 F z)^3-ratio 3 F z

/-- h = -(F'/F)' at every point where F is nonzero. -/
theorem potential_eq_neg_deriv (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    {z : ℂ} (hz : F z≠0) :
    potential F z = -deriv (fun w => deriv F w/F w) z := by
  have e := (hasDerivAt_ratio 1 F hF hz).deriv
  change deriv (ratio 1 F) z=ratio 2 F z-ratio 1 F z*ratio 1 F z at e
  have f : (fun w => deriv F w/F w)=ratio 1 F := by
    funext w
    simp only [ratio,iteratedDeriv_one]
  rw [f,e,potential]
  ring

private theorem hasDerivAt_potential (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    {z : ℂ} (hz : F z≠0) : HasDerivAt (potential F) (slope F z) z := by
  have d₁ := hasDerivAt_ratio 1 F hF hz
  have d₂ := hasDerivAt_ratio 2 F hF hz
  unfold potential slope
  convert (d₁.fun_pow 2).sub d₂ using 1 <;> dsimp <;> ring

private theorem hasDerivAt_slope (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    {z : ℂ} (hz : F z≠0) :
    HasDerivAt (slope F) (6*(potential F z)^2-H F z/(F z)^2) z := by
  have d₁ := hasDerivAt_ratio 1 F hF hz
  have d₂ := hasDerivAt_ratio 2 F hF hz
  have d₃ := hasDerivAt_ratio 3 F hF hz
  have d := (((d₁.fun_mul d₂).const_mul 3).sub ((d₁.fun_pow 3).const_mul 2)).sub d₃
  unfold slope
  convert d using 1 <;> dsimp [potential,H,ratio] <;> field_simp [hz] <;> ring

/-- Without assuming an equation for F, the discrepancy in h''=6h² is
the normalized Hirota differential. This is a pointwise complex derivative. -/
theorem potential_identity (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    {z : ℂ} (hz : F z≠0) :
    deriv (deriv (potential F)) z = 6*(potential F z)^2-H F z/(F z)^2 := by
  have e : deriv (potential F) =ᶠ[𝓝 z] slope F := by
    filter_upwards [hF.continuous.continuousAt.eventually_ne hz] with w hw
    exact (hasDerivAt_potential F hF hw).deriv
  rw [e.deriv_eq]
  exact (hasDerivAt_slope F hF hz).deriv

theorem potential_ode (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    {z : ℂ} (hz : F z≠0) (hH : H F z=0) :
    deriv (deriv (potential F)) z = 6*(potential F z)^2 := by
  rw [potential_identity F hF hz,hH,zero_div,sub_zero]

/-- The elliptic first integral has derivative zero at each nonzero point
where the Hirota equation holds. -/
theorem first_integral_derivative (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    {z : ℂ} (hz : F z≠0) (hH : H F z=0) :
    HasDerivAt (fun w => (deriv (potential F) w)^2-4*(potential F w)^3) 0 z := by
  have same : deriv (potential F) =ᶠ[𝓝 z] slope F := by
    filter_upwards [hF.continuous.continuousAt.eventually_ne hz] with w hw
    exact (hasDerivAt_potential F hF hw).deriv
  have de := (hasDerivAt_slope F hF hz).congr_of_eventuallyEq same
  rw [hH,zero_div,sub_zero] at de
  have dh := hasDerivAt_potential F hF hz
  convert (de.fun_pow 2).sub ((dh.fun_pow 3).const_mul 4) using 1 <;>
    simp only [dh.deriv] <;> ring

#print axioms symmetric_fourth
#print axioms magnetic_covariance
#print axioms potential_ode
#print axioms first_integral_derivative
end AbrikosovHirota
