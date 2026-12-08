import Campaign.WignerFiniteSharp
import Campaign.WignerGaussianTranslation

/-! Translation of the polynomial in a physical polynomial–Gaussian state.
The underlying Gaussian stays centered. The Wigner transform acquires an
explicit positive factor and its sign distribution is translated. -/

noncomputable section

open Polynomial Complex MeasureTheory ProbabilityTheory
open scoped Polynomial ComplexConjugate
namespace WignerPolynomialCenter

open WignerFiniteSharp WignerSlicePolynomial WignerExtremizer

def translate (P : ℂ[X]) (a b : ℝ) : ℂ[X] :=
  P.comp (X+C ((a:ℂ)+I*b))

@[simp] theorem translate_eval (P : ℂ[X]) (a b : ℝ) (z : ℂ) :
    (translate P a b).eval z = P.eval (z+((a:ℂ)+I*b)) := by
  simp [translate]

@[simp] theorem translate_degree (P : ℂ[X]) (a b : ℝ) :
    (translate P a b).natDegree = P.natDegree := by
  rw [translate, natDegree_comp, natDegree_X_add_C, mul_one]

private theorem shifted_integrand (P : ℂ[X]) (a b x p t : ℝ) :
    (lagPolynomial (translate P a b) x).eval ((t:ℂ)+(-2*I*p)/2) =
    (lagPolynomial P (x+a)).eval ((t:ℂ)+(-2*I*(p-b:ℝ))/2) := by
  simp only [translate,lagPolynomial,Polynomial.map_comp,Polynomial.map_add,
    Polynomial.map_X,Polynomial.map_C,Polynomial.map_mul,eval_mul,eval_comp,eval_add,eval_sub,eval_X,eval_C,
    map_add,map_mul,Complex.conj_I,Complex.conj_ofReal,ofReal_add,ofReal_sub]
  congr 2 <;> ring

theorem translated_factor (P : ℂ[X]) (a b x p : ℝ) :
    (complexFactor (translate P a b) x).eval (p:ℂ) =
      (complexFactor P (x+a)).eval ((p-b:ℝ):ℂ) := by
  simp only [complexFactor,eval_comp,eval_mul,eval_C,eval_X,
    WignerGaussianTranslation.tilted_polynomial]
  apply integral_congr_ae
  filter_upwards with t
  exact shifted_integrand P a b x p t

private theorem radial_form (P : ℂ[X]) (x p : ℝ) :
    wigner (gaussianState P) x p =
      ((Real.sqrt Real.pi / Real.pi * Real.exp (-(x^2+p^2)):ℝ):ℂ) *
        (complexFactor P x).eval (p:ℂ) := by
  rw [wigner_eq_fourier_lag, fourier_eq_complexFactor,neg_add,Real.exp_add]
  push_cast
  ring

/-- Exact Wigner covariance for a complex translation of the state polynomial.
Physical units are ℏ = 1. -/
theorem wigner_translate (P : ℂ[X]) (a b x p : ℝ) :
    wigner (gaussianState (translate P a b)) x p =
      ((Real.exp (-x^2-p^2+(x+a)^2+(p-b)^2) : ℝ):ℂ) *
        wigner (gaussianState P) (x+a) (p-b) := by
  rw [radial_form, radial_form, translated_factor]
  have he : Real.exp (-x^2-p^2+(x+a)^2+(p-b)^2) *
      Real.exp (-((x+a)^2+(p-b)^2)) = Real.exp (-(x^2+p^2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← he]
  push_cast
  ring

theorem translate_negative_iff (P : ℂ[X]) (a b x p : ℝ) :
    (wigner (gaussianState (translate P a b)) x p).re < 0 ↔
      (wigner (gaussianState P) (x+a) (p-b)).re < 0 := by
  rw [wigner_translate,Complex.re_ofReal_mul]
  rw [mul_neg_iff]
  have h := Real.exp_pos (-x^2-p^2+(x+a)^2+(p-b)^2)
  constructor
  · rintro (⟨_,hn⟩ | ⟨hn,_⟩)
    · exact hn
    · linarith
  · exact fun hn => Or.inl ⟨h,hn⟩

/-- Center an arbitrary phase-space location without moving the Gaussian
envelope in the position wavefunction. -/
def atCenter (P : ℂ[X]) (x₀ p₀ : ℝ) : ℂ[X] := translate P x₀ (-p₀)

@[simp] theorem atCenter_degree (P : ℂ[X]) (x₀ p₀ : ℝ) :
    (atCenter P x₀ p₀).natDegree = P.natDegree :=
  translate_degree P x₀ (-p₀)

theorem atCenter_negative_iff (P : ℂ[X]) (x₀ p₀ x p : ℝ) :
    (wigner (gaussianState (atCenter P x₀ p₀)) x p).re < 0 ↔
      (wigner (gaussianState P) (x+x₀) (p+p₀)).re < 0 := by
  simpa [atCenter] using translate_negative_iff P x₀ (-p₀) x p

/-- Nonemptiness and coverage by an arbitrary centered test region transport
together. For an ellipse take K(x,p) to be (x/A)^2+(p/B)^2 ≤ 1. -/
theorem atCenter_cover (P : ℂ[X]) (x₀ p₀ : ℝ) (K : ℝ → ℝ → Prop)
    (negative : ∃ x p : ℝ, (wigner (gaussianState P) x p).re < 0)
    (cover : ∀ x p : ℝ, (wigner (gaussianState P) x p).re < 0 → K (x-x₀) (p-p₀)) :
    (∃ x p : ℝ, (wigner (gaussianState (atCenter P x₀ p₀)) x p).re < 0) ∧
      ∀ x p : ℝ, (wigner (gaussianState (atCenter P x₀ p₀)) x p).re < 0 → K x p := by
  constructor
  · obtain ⟨x,p,h⟩ := negative
    refine ⟨x-x₀,p-p₀,(atCenter_negative_iff _ _ _ _ _).2 ?_⟩
    simpa using h
  · intro x p h
    simpa using cover (x+x₀) (p+p₀) ((atCenter_negative_iff _ _ _ _ _).1 h)

end WignerPolynomialCenter
