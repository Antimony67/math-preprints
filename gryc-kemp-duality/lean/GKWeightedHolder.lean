import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A change of Gaussian scale for the four-thirds norm in complex dimension one.
Lebesgue measure is used in each integral; the Gaussian normalization constants
are displayed explicitly. -/
noncomputable section
namespace GKWeightedHolder
open MeasureTheory

private theorem root_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} (hF : Integrable F μ) (hF0 : ∀ x, 0 ≤ F x)
    {p : ℝ} (hp : 0 < p) :
    MemLp (fun x => (F x) ^ p⁻¹) (ENNReal.ofReal p) μ := by
  have hme : AEStronglyMeasurable (fun x => (F x) ^ p⁻¹) μ :=
    (Real.continuous_rpow_const (inv_nonneg.mpr hp.le)).comp_aestronglyMeasurable hF.1
  apply (integrable_norm_rpow_iff hme (by simp [hp]) ENNReal.ofReal_ne_top).1
  have eq : (fun x => ‖(F x)^p⁻¹‖ ^ (ENNReal.ofReal p).toReal) = F := by
    funext x
    rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (Real.rpow_nonneg (hF0 x) _),
      Real.rpow_inv_rpow (hF0 x) hp.ne']
  rw [eq]
  exact hF

/-- Cubed Hölder for positive densities. Integrability of the mixed density
follows from integrability of the two endpoint densities. -/
theorem two_thirds_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F G : Ω → ℝ) (hF : Integrable F μ) (hG : Integrable G μ)
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x) :
    Integrable (fun x => (F x)^(2/3:ℝ) * (G x)^(1/3:ℝ)) μ ∧
    (∫ x, (F x)^(2/3:ℝ) * (G x)^(1/3:ℝ) ∂μ)^3 ≤
      (∫ x, F x ∂μ)^2 * (∫ x, G x ∂μ) := by
  have hpq : Real.HolderConjugate (3/2:ℝ) 3 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal (3/2:ℝ)) (ENNReal.ofReal 3) :=
    hpq.ennrealOfReal
  let U (x : Ω) := (F x)^((3/2:ℝ)⁻¹)
  let V (x : Ω) := (G x)^((3:ℝ)⁻¹)
  have hmU : MemLp U (ENNReal.ofReal (3/2:ℝ)) μ := root_memLp hF hF0 (by norm_num)
  have hmV : MemLp V (ENNReal.ofReal 3) μ := root_memLp hG hG0 (by norm_num)
  have hu (x : Ω) : 0 ≤ U x := Real.rpow_nonneg (hF0 x) _
  have hv (x : Ω) : 0 ≤ V x := Real.rpow_nonneg (hG0 x) _
  have hUi (x : Ω) : (U x)^(3/2:ℝ) = F x :=
    Real.rpow_inv_rpow (hF0 x) (by norm_num)
  have hVi (x : Ω) : (V x)^(3:ℝ) = G x :=
    Real.rpow_inv_rpow (hG0 x) (by norm_num)
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (μ := μ) (f := U) (g := V) (ae_of_all _ hu) (ae_of_all _ hv) hmU hmV
  simp only [hUi, hVi] at holder
  have cube := pow_le_pow_left₀ (integral_nonneg (μ := μ)
    (fun x => mul_nonneg (hu x) (hv x))) holder 3
  have nnF : 0 ≤ ∫ x, F x ∂μ := integral_nonneg hF0
  have nnG : 0 ≤ ∫ x, G x ∂μ := integral_nonneg hG0
  have first : ((∫ x, F x ∂μ)^(1/(3/2):ℝ))^3 = (∫ x, F x ∂μ)^2 := by
    rw [← Real.rpow_mul_natCast nnF]
    norm_num [Real.rpow_two]
  have second : ((∫ x, G x ∂μ)^(1/3:ℝ))^3 = ∫ x, G x ∂μ := by
    rw [← Real.rpow_mul_natCast nnG]
    norm_num
  rw [mul_pow, first, second] at cube
  have eU : (3/2:ℝ)⁻¹ = 2/3 := by norm_num
  have eV : (3:ℝ)⁻¹ = 1/3 := by norm_num
  have product_integrable := hmU.integrable_mul hmV
  have product_eq : U * V = fun x => U x * V x := by
    funext x
    exact Pi.mul_apply U V x
  rw [product_eq] at product_integrable
  exact ⟨by simpa only [U,V,eU,eV] using product_integrable,
    by simpa only [U,V,eU,eV] using cube⟩

theorem complex_gaussian_mass (s : ℝ) (hs : 0 < s) :
    (∫ z : ℂ, Real.exp (-s * ‖z‖^2)) = Real.pi / s := by
  have h := Complex.integral_exp_neg_mul_rpow (p := (2:ℝ)) (b := s) (by norm_num) hs
  norm_num [Real.rpow_two, Real.rpow_neg_one, Real.Gamma_two, div_eq_mul_inv] at h
  simpa only [neg_mul, div_eq_mul_inv] using h

/-- Only the integrability of the Gaussian quadratic moment is required.
The numerator and denominator are the actual normalized planar Gaussian moments. -/
theorem weighted_holder (f : ℂ → ℂ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hf : Integrable (fun z : ℂ => ‖f z‖^2 * Real.exp (-s * ‖z‖^2))) :
    Integrable (fun z : ℂ => ‖f z‖^(4/3:ℝ) * Real.exp (-(2/3:ℝ) * ‖z‖^2)) ∧
    ((2/(3*Real.pi)) * ∫ z : ℂ, ‖f z‖^(4/3:ℝ) * Real.exp (-(2/3:ℝ) * ‖z‖^2))^3
      ≤ 4 * ((s/Real.pi) * ∫ z : ℂ, ‖f z‖^2 * Real.exp (-s * ‖z‖^2))^2 /
          (27*(1-s)*s^2) := by
  let F (z : ℂ) := ‖f z‖^2 * Real.exp (-s * ‖z‖^2)
  let G (z : ℂ) := Real.exp (-(2*(1-s)) * ‖z‖^2)
  have hpos : 0 < 1-s := sub_pos.mpr hs1
  have gval : (∫ z, G z) = Real.pi / (2*(1-s)) :=
    complex_gaussian_mass _ (by positivity)
  have gI : Integrable G := Integrable.of_integral_ne_zero
    (show (∫ z, G z) ≠ 0 by rw [gval]; positivity)
  have mix (z : ℂ) : (F z)^(2/3:ℝ) * (G z)^(1/3:ℝ) =
      ‖f z‖^(4/3:ℝ) * Real.exp (-(2/3:ℝ) * ‖z‖^2) := by
    dsimp only [F,G]
    have power : (‖f z‖^2)^(2/3:ℝ) = ‖f z‖^(4/3:ℝ) := by
      rw [← Real.rpow_natCast_mul (norm_nonneg _) 2]
      norm_num
    rw [Real.mul_rpow (sq_nonneg _) (Real.exp_pos _).le, power,
      ← Real.exp_mul, ← Real.exp_mul, mul_assoc, ← Real.exp_add]
    rw [show (-s * ‖z‖^2)*(2/3) + (-(2*(1-s)) * ‖z‖^2)*(1/3) =
      -(2/3)*‖z‖^2 by ring]
  obtain ⟨integrable, cube⟩ := two_thirds_holder (μ := volume) F G hf gI
    (fun z => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (fun z => (Real.exp_pos _).le)
  simp only [mix] at integrable cube
  rw [gval] at cube
  refine ⟨integrable, ?_⟩
  calc
    _ = (2/(3*Real.pi))^3 *
        (∫ z : ℂ, ‖f z‖^(4/3:ℝ) * Real.exp (-(2/3:ℝ)*‖z‖^2))^3 := mul_pow _ _ _
    _ ≤ (2/(3*Real.pi))^3 * ((∫ z, F z)^2 * (Real.pi/(2*(1-s)))) :=
      mul_le_mul_of_nonneg_left cube (by positivity)
    _ = _ := by
      change (2/(3*Real.pi))^3 * ((∫ z, F z)^2 * (Real.pi/(2*(1-s)))) =
        4*((s/Real.pi)*(∫ z, F z))^2/(27*(1-s)*s^2)
      field_simp [Real.pi_ne_zero, hpos.ne', hs.ne']
      ring

end GKWeightedHolder
