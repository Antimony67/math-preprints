import Campaign.WignerPolynomialFactorization
import Mathlib.Data.Nat.Choose.Sum

/-! Complex completion of the square for an arbitrary polynomial times a Gaussian. -/
noncomputable section
namespace WignerGaussianTranslation
open Polynomial Finset Complex MeasureTheory ProbabilityTheory

private noncomputable abbrev γ : Measure ℝ := gaussianReal 0 (1/2)

private theorem gaussian_power (i : ℕ) : Integrable (fun t : ℝ => (t:ℂ)^i) γ := by
  have hz : (0:ℂ).re ∈ interior (integrableExpSet id γ) := by
    simp [integrableExpSet_id_gaussianReal]
  simpa using integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hz i

private theorem shifted_pow (n : ℕ) (z : ℂ) :
    (∫ t : ℝ, ((t:ℂ)+z)^n ∂γ) =
      ∑ i ∈ range (n+1), (z^(n-i)*(n.choose i:ℂ)) * ∫ t : ℝ, (t:ℂ)^i ∂γ := by
  simp_rw [add_pow]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i hi
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    ring
  · intro i _
    exact ((gaussian_power i).mul_const _).mul_const _

private theorem shifted_integrable (P : ℂ[X]) (z : ℂ) :
    Integrable (fun t : ℝ => P.eval ((t:ℂ)+z)) γ := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa [Pi.add_def] using hp.add hq
  | monomial n c =>
    simp only [eval_monomial]
    apply Integrable.const_mul
    simp_rw [add_pow]
    apply integrable_finsetSum
    intro i _
    exact ((gaussian_power i).mul_const _).mul_const _

private theorem shifted_differentiable (P : ℂ[X]) :
    Differentiable ℂ (fun z : ℂ => ∫ t : ℝ, P.eval ((t:ℂ)+z) ∂γ) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    have eq (z : ℂ) : (∫ t : ℝ, (P+Q).eval ((t:ℂ)+z) ∂γ) =
        (∫ t : ℝ, P.eval ((t:ℂ)+z) ∂γ)+(∫ t : ℝ, Q.eval ((t:ℂ)+z) ∂γ) := by
      simp only [eval_add]
      exact integral_add (shifted_integrable P z) (shifted_integrable Q z)
    simpa only [eq,Pi.add_def] using hp.add hq
  | monomial n c =>
    simp only [eval_monomial, integral_const_mul,shifted_pow]
    fun_prop



/-- The Gaussian polynomial moment transform is an ordinary translation by
half the complex tilt, followed by expectation at variance 1/2. -/
theorem tilted_polynomial (P : ℂ[X]) (z : ℂ) :
    (WignerSlicePolynomial.momentTransform P).eval z =
      ∫ t : ℝ, P.eval ((t:ℂ)+z/2) ∂gaussianReal 0 (1/2) := by
  let T := WignerSlicePolynomial.momentTransform P
  have diff : Differentiable ℂ (fun w : ℂ => ∫ t : ℝ, P.eval ((t:ℂ)+w/2) ∂γ) :=
    (shifted_differentiable P).comp (by fun_prop)
  apply congrFun (WignerSlicePolynomial.entire_eq_of_real T.differentiable diff _ ) z
  intro r
  have ht := WignerSlicePolynomial.momentTransform_eval P (r:ℂ)
  rw [WignerSlicePolynomial.gaussian_convert] at ht
  rw [WignerSlicePolynomial.gaussian_convert]
  have translate :
      (∫ t : ℝ, Complex.exp (-(t:ℂ)^2)*(P.eval (t:ℂ)*Complex.exp ((r:ℂ)*t))) =
      Complex.exp ((r:ℂ)^2/4) *
      ∫ t : ℝ, Complex.exp (-(t:ℂ)^2)*P.eval ((t:ℂ)+(r:ℂ)/2) := by
    rw [← integral_const_mul]
    rw [← integral_sub_right_eq_self (fun t : ℝ => Complex.exp ((r:ℂ)^2/4) *
      (Complex.exp (-(t:ℂ)^2)*P.eval ((t:ℂ)+(r:ℂ)/2))) (r/2)]
    apply integral_congr_ae
    filter_upwards with t
    push_cast
    rw [sub_add_cancel]
    have sq : (r:ℂ)^2/4 - ((t:ℂ)-r/2)^2 = -(t:ℂ)^2 + r*t := by ring
    calc
      _ = Complex.exp (-(t:ℂ)^2 + r*t) * P.eval (t:ℂ) := by rw [Complex.exp_add]; ring
      _ = _ := by rw [←sq, sub_eq_add_neg, Complex.exp_add]; ring
  rw [translate] at ht
  change T.eval (r:ℂ) = _
  apply mul_right_cancel₀ (Complex.exp_ne_zero ((r:ℂ)^2/4))
  calc
    T.eval (r:ℂ) * Complex.exp ((r:ℂ)^2/4) = _ := ht.symm
    _ = _ := by ring

theorem fourier_polynomial_translate (P : ℂ[X]) (p : ℝ) :
    (∫ t : ℝ, Complex.exp (-(t:ℂ)^2) * (P.eval (t:ℂ) * Complex.exp ((-2*I*p)*t))) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (-(p:ℂ)^2) *
        ∫ t : ℝ, P.eval ((t:ℂ)-I*p) ∂gaussianReal 0 (1/2) := by
  have h := WignerSlicePolynomial.momentTransform_eval P (-2*I*p)
  rw [WignerSlicePolynomial.gaussian_convert, tilted_polynomial] at h
  have square : (-2*I*(p:ℂ))^2/4 = -(p:ℂ)^2 := by ring_nf; simp
  have half : -2*I*(p:ℂ)/2 = -(I*p) := by ring
  rw [square, half] at h
  have hsp : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have eq := (inv_mul_eq_iff_eq_mul₀ hsp).mp h
  rw [eq]
  simp only [sub_eq_add_neg]
  ring

#print axioms tilted_polynomial
#print axioms fourier_polynomial_translate
end WignerGaussianTranslation
