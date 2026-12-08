module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-! A zero of a probability characteristic function forces a spatial strip
of positive width, quantified by its second moment. -/
public section
namespace WignerStripWidth
open MeasureTheory

private theorem cosine_integral_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : ℝ) (zero : charFun μ (2*s)=0) : (∫ q, Real.cos (2*s*q) ∂μ) = 0 := by
  let phase := fun q : ℝ => Complex.exp ((((2*s*q:ℝ) : ℂ))*Complex.I)
  have hi : Integrable phase μ := by
    apply Integrable.mono' (g := fun _ : ℝ => (1:ℝ)) (integrable_const _)
    · exact (by fun_prop : Continuous phase).aestronglyMeasurable
    · filter_upwards with q
      exact (Complex.norm_exp_ofReal_mul_I (2*s*q)).le
  have hzero : ∫ q, phase q ∂μ = 0 := by
    simpa [phase,charFun_apply_real] using zero
  have re := integral_re hi
  change ∫ q, (phase q).re ∂μ = (∫ q, phase q ∂μ).re at re
  rw [hzero] at re
  simpa only [phase, Complex.exp_ofReal_mul_I_re, Complex.zero_re] using re

private theorem integrable_cosine (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    Integrable (fun q : ℝ => Real.cos (2*s*q)) μ := by
  apply Integrable.mono' (g := fun _ : ℝ => (1:ℝ)) (integrable_const _)
  · exact (by fun_prop : Continuous _).aestronglyMeasurable
  · filter_upwards with q
    simpa using Real.abs_cos_le_one (2*s*q)

theorem second_moment_at_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : ℝ) (finite : Integrable (fun q : ℝ => q^2) μ) (zero : charFun μ (2*s)=0) :
    1 ≤ 2*s^2 * ∫ q : ℝ, q^2 ∂μ := by
  have hcos := cosine_integral_zero μ s zero
  have hci := integrable_cosine μ s
  have bound : (∫ q : ℝ, 1 - Real.cos (2*s*q) ∂μ) ≤ ∫ q : ℝ, (2*s^2)*q^2 ∂μ := by
    apply integral_mono ((integrable_const _).sub hci) (finite.const_mul _)
    intro q
    change 1 - Real.cos (2*s*q) ≤ (2*s^2)*q^2
    nlinarith only [Real.one_sub_sq_div_two_le_cos (x:=2*s*q)]
  simpa [integral_sub (integrable_const _) hci,hcos,integral_const_mul] using bound

theorem zero_separation (μ : Measure ℝ) [IsProbabilityMeasure μ] (s M : ℝ)
    (pos : 0<M) (finite : Integrable (fun q : ℝ => q^2) μ)
    (moment : (∫ q : ℝ, q^2 ∂μ) ≤ M^2) (zero : charFun μ (2*s)=0) :
    1/(Real.sqrt 2*M) ≤ |s| := by
  have h := (second_moment_at_zero μ s finite zero).trans
    (mul_le_mul_of_nonneg_left moment (by positivity))
  have hp : 0<Real.sqrt 2*M := by positivity
  apply (div_le_iff₀ hp).mpr
  have eq : (|s| * (Real.sqrt 2*M))^2 = 2*s^2*M^2 := by
    simp [mul_pow, sq_abs]
    ring
  by_contra! bad
  have nonneg : 0 ≤ |s| * (Real.sqrt 2*M) := by positivity
  have z := sq_lt_sq' (by linarith : -(1:ℝ) < |s| * (Real.sqrt 2*M)) bad
  nlinarith only [z,eq,h]

/-- A quadratic minorant tangent to cosine at ±π/2. -/
theorem cosine_minorant (x : ℝ) : Real.pi/4 - x^2/Real.pi ≤ Real.cos x := by
  let g : ℝ → ℝ := Real.cos + fun t : ℝ => t^2/Real.pi
  have dg (t : ℝ) : HasDerivAt g (-Real.sin t + 2*t/Real.pi) t := by
    simpa [g] using (Real.hasDerivAt_cos t).add (((hasDerivAt_pow 2 t).div_const Real.pi))
  have gc : Continuous g := continuous_iff_continuousAt.mpr (fun t => (dg t).continuousAt)
  have low : AntitoneOn g (Set.Icc 0 (Real.pi/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) gc.continuousOn
    · exact fun t _ => (dg t).differentiableAt.differentiableWithinAt
    · intro t ht
      have mem := interior_subset ht
      rw [(dg t).deriv]
      linarith [show 2*t/Real.pi ≤ Real.sin t by
        simpa [div_mul_eq_mul_div] using Real.mul_le_sin mem.1 mem.2]
  have high : MonotoneOn g (Set.Ici (Real.pi/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) gc.continuousOn
    · exact fun t _ => (dg t).differentiableAt.differentiableWithinAt
    · intro t ht
      have mem : Real.pi/2 ≤ t := interior_subset ht
      rw [(dg t).deriv]
      have one : 1 ≤ 2*t/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith)
      linarith [Real.sin_le_one t]
  have minimum : g (Real.pi/2) ≤ g |x| := by
    rcases le_total |x| (Real.pi/2) with h|h
    · exact low ⟨abs_nonneg _,h⟩ ⟨by positivity,le_rfl⟩ h
    · exact high le_rfl h h
  have val : g (Real.pi/2) = Real.pi/4 := by
    dsimp [g]; rw [Real.cos_pi_div_two]; field_simp; ring
  rw [val] at minimum
  simpa [g, Real.cos_abs, sq_abs, sub_le_iff_le_add] using minimum

theorem sharp_zero_separation (μ : Measure ℝ) [IsProbabilityMeasure μ] (s M : ℝ)
    (pos : 0<M) (finite : Integrable (fun q : ℝ => q^2) μ)
    (moment : (∫ q : ℝ, q^2 ∂μ) ≤ M^2) (zero : charFun μ (2*s)=0) :
    Real.pi/(4*M) ≤ |s| := by
  have hcos := cosine_integral_zero μ s zero
  have bound : (∫ q : ℝ, Real.pi/4 - Real.cos (2*s*q) ∂μ) ≤
      ∫ q : ℝ, (4*s^2/Real.pi)*q^2 ∂μ := by
    apply integral_mono ((integrable_const _).sub (integrable_cosine μ s)) (finite.const_mul _)
    intro q
    change Real.pi/4 - Real.cos (2*s*q) ≤ 4*s^2/Real.pi*q^2
    have h := cosine_minorant (2*s*q)
    rw [show 4*s^2/Real.pi*q^2 = (2*s*q)^2/Real.pi by ring]
    linarith only [h]
  rw [integral_sub (integrable_const _) (integrable_cosine μ s),hcos,integral_const_mul] at bound
  have hb : Real.pi/4 ≤ (4*s^2/Real.pi)*M^2 :=
    (by simpa using bound : Real.pi/4 ≤ 4*s^2/Real.pi*(∫ q : ℝ, q^2 ∂μ)).trans
      (mul_le_mul_of_nonneg_left moment (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos] at hb
  apply (div_le_iff₀ (by positivity : 0<4*M)).mpr
  by_contra! bad
  have nonneg : 0 ≤ |s| * (4*M) := by positivity
  have z := sq_lt_sq' (by linarith [Real.pi_pos] : -Real.pi < |s| * (4*M)) bad
  rw [mul_pow, sq_abs] at z
  nlinarith only [z,hb]

/-- A root with real part u excluded to distance c from the complement of
[-b,b] lies in the narrower strip. -/
theorem interior_strip {u b c : ℝ} (hb : 0≤b) (hc : 0<c)
    (sep : ∀ x : ℝ, b < |x| → c ≤ |x-u|) : |u|+c ≤ b := by
  have upper (v : ℝ) (mv : ∀ x : ℝ, b<x → c ≤ |x-v|) : v+c ≤ b := by
    by_contra! h
    have vb : v≤b := by
      by_contra! hv
      simpa using (not_le.mpr hc) (by simpa using mv v hv)
    let x := (b+v+c)/2
    have hx : b<x := by dsimp [x]; linarith
    have d := mv x hx
    rw [abs_of_nonneg (by linarith : 0≤x-v)] at d
    dsimp [x] at d
    linarith
  by_cases hu : 0≤u
  · rw [abs_of_nonneg hu]
    exact upper u (fun x hx => sep x (hx.trans_le (le_abs_self x)))
  · rw [abs_of_neg (lt_of_not_ge hu)]
    apply upper (-u)
    intro x hx
    have := sep (-x) (by rw [abs_neg, abs_of_nonneg (by linarith : 0≤x)]; exact hx)
    rw [show -x-u = -(x-(-u)) by ring, abs_neg] at this
    exact this

#print axioms sharp_zero_separation
#print axioms zero_separation
#print axioms interior_strip
end WignerStripWidth
