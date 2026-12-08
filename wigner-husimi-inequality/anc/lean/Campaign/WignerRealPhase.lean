import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An integrated real-phase bound. Doubling the phase before integrating
turns its Fourier moment into a quadratic form, while keeping the modulus
of the original amplitude. -/
noncomputable section
namespace WignerRealPhase
open MeasureTheory Complex
open scoped ComplexConjugate

def doubled (w : ℂ) : ℂ := w^2 / (‖w‖ : ℂ)

@[simp] theorem norm_doubled (w : ℂ) : ‖doubled w‖ = ‖w‖ := by
  by_cases h : w=0
  · simp [h,doubled]
  · rw [doubled,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    field_simp [norm_ne_zero_iff.mpr h]

theorem doubled_mul (z w : ℂ) : doubled (z*w)=doubled z*doubled w := by
  simp only [doubled,norm_mul,Complex.ofReal_mul,mul_pow]
  ring

@[simp] theorem doubled_star (w : ℂ) : doubled (conj w)=conj (doubled w) := by
  simp [doubled, map_div₀]

theorem doubled_unit {w : ℂ} (hw : ‖w‖=1) : doubled w=w^2 := by simp [doubled,hw]

theorem measurable_doubled : Measurable doubled := by
  unfold doubled
  fun_prop

/-- Tangent majorant for the absolute real part, including the zero case. -/
theorem point_bound (w : ℂ) {l : ℝ} (hl : 0<l) :
    |w.re| ≤ (l/2+1/(4*l))*‖w‖ + (1/(4*l))*(doubled w).re := by
  by_cases h : w=0
  · simp [h,doubled]
  have m := norm_pos_iff.mpr h
  have rel : ‖w‖ * (doubled w).re = w.re^2-w.im^2 := by
    have c : (‖w‖ : ℂ) * doubled w=w^2 := by
      dsimp [doubled]
      field_simp [norm_ne_zero_iff.mpr h]
    have := congrArg Complex.re c
    simpa [pow_two,Complex.mul_re] using this
  have sq : ‖w‖^2 = w.re^2+w.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  apply (mul_le_mul_iff_of_pos_right (show 0<4*l*‖w‖ by positivity)).mp
  field_simp
  apply (mul_le_mul_iff_of_pos_right m).mp
  nlinarith only [sq_nonneg (|w.re|-l*‖w‖),sq_abs w.re,rel,sq]

/-- The estimate uses the actual integral of the phase-doubled function,
which can have cancellation even if the original amplitude has large L¹. -/
theorem integral_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} (g : X→ℂ)
    (hi : Integrable g μ) {l : ℝ} (hl : 0<l) :
    (∫ x, |(g x).re| ∂μ) ≤ (l/2+1/(4*l))*(∫ x, ‖g x‖ ∂μ) +
      (1/(4*l))*(∫ x, doubled (g x) ∂μ).re := by
  have hd : Integrable (fun x => doubled (g x)) μ :=
    hi.norm.mono' (measurable_doubled.comp_aemeasurable hi.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun x => by simp)
  have H := integral_mono (hi.re.abs)
    ((hi.norm.const_mul (l/2+1/(4*l))).add (hd.re.const_mul (1/(4*l))))
    (fun x => point_bound (g x) hl)
  calc
    _ ≤ ∫ x, (l/2+1/(4*l))*‖g x‖ + (1/(4*l))*(doubled (g x)).re ∂μ := H
    _ = _ := by
      rw [integral_add,integral_const_mul,integral_const_mul]
      · congr 2
        exact integral_re hd
      · exact hi.norm.const_mul _
      · exact hd.re.const_mul _

/-- The Plancherel bound L/4 on the first doubled harmonic gives a strict
universal factor sqrt(5/8) relative to discarding all phases. -/
theorem first_harmonic_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} (g : X→ℂ)
    (hi : Integrable g μ)
    (moment : (∫ x, doubled (g x) ∂μ).re ≤ (∫ x, ‖g x‖ ∂μ)/4) :
    (∫ x, |(g x).re| ∂μ) ≤ Real.sqrt (5/8) * (∫ x, ‖g x‖ ∂μ) := by
  let l : ℝ := Real.sqrt (5/8)
  have hl : 0<l := by dsimp [l]; positivity
  have hl2 : l^2=5/8 := Real.sq_sqrt (by norm_num)
  apply (integral_bound g hi hl).trans
  apply (mul_le_mul_iff_of_pos_right (show 0<4*l by positivity)).mp
  change _ ≤ (l*_)*(4*l)
  field_simp
  nlinarith only [moment,congrArg (fun t : ℝ => t * (∫ x, ‖g x‖ ∂μ)) hl2]

#print axioms first_harmonic_bound
end WignerRealPhase
