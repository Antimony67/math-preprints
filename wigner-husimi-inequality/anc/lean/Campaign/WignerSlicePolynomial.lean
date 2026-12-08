module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Analytic continuation of a polynomial Gaussian Wigner slice. -/

public section
namespace WignerSlicePolynomial

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped Topology Polynomial

/-- Gaussian shift in the momentum integral of the slice identity. -/
@[expose] noncomputable def gaussianShift (V : ℝ[X]) (y : ℂ) : ℂ :=
  ∫ p : ℝ, Complex.exp (-((p : ℂ) + y)^2) * ((V.eval p : ℝ) : ℂ)

/-- The conjugation acts on coefficients, keeping the continuation variable
holomorphic. -/
@[expose] noncomputable def slicePair (P : ℂ[X]) (x : ℝ) (y : ℂ) : ℂ :=
  P.eval (x + I*y) * (P.map (starRingEnd ℂ)).eval (x - I*y)

private noncomputable abbrev gauss : Measure ℝ := gaussianReal 0 (1/2)

private lemma gaussian_interior (z : ℂ) : z.re ∈ interior (integrableExpSet id gauss) := by
  simp [integrableExpSet_id_gaussianReal]

private noncomputable def laplaceIntegrand (V : ℝ[X]) (z : ℂ) (p : ℝ) : ℂ :=
  ((V.eval p : ℝ) : ℂ) * Complex.exp (z*p)

private lemma integrable_laplace (V : ℝ[X]) (z : ℂ) :
    Integrable (laplaceIntegrand V z) gauss := by
  induction V using Polynomial.induction_on' with
  | add P Q hp hq =>
    unfold laplaceIntegrand
    simpa [laplaceIntegrand, add_mul, Pi.add_def] using hp.add hq
  | monomial n c =>
    unfold laplaceIntegrand
    simpa [laplaceIntegrand, mul_assoc] using
      (integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet (gaussian_interior z) n).const_mul
        (c : ℂ)

private noncomputable def laplace (V : ℝ[X]) (z : ℂ) : ℂ :=
  ∫ p, laplaceIntegrand V z p ∂gauss

private lemma differentiable_laplace (V : ℝ[X]) : Differentiable ℂ (laplace V) := by
  induction V using Polynomial.induction_on' with
  | add P Q hp hq =>
    have h : laplace (P+Q) = fun z => laplace P z + laplace Q z := by
      ext z
      rw [laplace, laplace, laplace, ← integral_add (integrable_laplace P z) (integrable_laplace Q z)]
      simp [laplaceIntegrand, add_mul]
    rw [h]
    exact hp.add hq
  | monomial n c =>
    intro z
    have h : laplace (Polynomial.monomial n c) = fun w : ℂ =>
        (c : ℂ) * ∫ p : ℝ, (p : ℂ)^n * Complex.exp (w*p) ∂gauss := by
      ext w
      rw [laplace, ← integral_const_mul]
      simp [laplaceIntegrand, mul_assoc]
    rw [h]
    simpa using ((hasDerivAt_integral_pow_mul_exp (gaussian_interior z) n).const_mul
      (c : ℂ)).differentiableAt

/-- The variance-one-half Gaussian, expressed as its Lebesgue density. -/
theorem gaussian_convert (f : ℝ → ℂ) :
    ∫ p, f p ∂gaussianReal 0 (1/2) = (Real.sqrt Real.pi : ℂ)⁻¹ *
      ∫ p : ℝ, Complex.exp (-((p : ℂ)^2)) * f p := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1/2 : NNReal) ≠ 0), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp [gaussianPDFReal, Complex.real_smul, ← mul_assoc, Complex.ofReal_exp]
  left
  have h : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
  field_simp

private lemma gaussianShift_eq (V : ℝ[X]) (z : ℂ) :
    gaussianShift V z = (Real.sqrt Real.pi : ℂ) * Complex.exp (-z^2) * laplace V (-2*z) := by
  rw [laplace, gaussian_convert]
  have h : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [show ∀ k : ℂ, (Real.sqrt Real.pi : ℂ) * Complex.exp (-z^2) *
      ((Real.sqrt Real.pi : ℂ)⁻¹ * k) = Complex.exp (-z^2) * k from fun k => by field_simp,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [laplaceIntegrand]
  rw [show -((p:ℂ)+z)^2 = -z^2 + (-((p:ℂ)^2) + (-2*z)*p) from by ring,
    Complex.exp_add, Complex.exp_add]
  ring

theorem differentiable_gaussianShift (V : ℝ[X]) : Differentiable ℂ (gaussianShift V) := by
  have h : gaussianShift V = fun z => (Real.sqrt Real.pi : ℂ) * Complex.exp (-z^2) *
      laplace V (-2*z) := funext (gaussianShift_eq V)
  rw [h]
  apply Differentiable.mul
  · fun_prop
  · exact (differentiable_laplace V).comp (by fun_prop)

private theorem differentiable_slicePair (P : ℂ[X]) (x : ℝ) :
    Differentiable ℂ (slicePair P x) :=
  (P.differentiable.comp (by fun_prop)).mul ((P.map (starRingEnd ℂ)).differentiable.comp (by fun_prop))

theorem entire_eq_of_real {F G : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (hr : ∀ t : ℝ, F t = G t) : F = G := by
  apply AnalyticOnNhd.eq_of_frequently_eq (z₀ := (0 : ℂ))
    (fun z _ => hF.analyticAt z) (fun z _ => hG.analyticAt z)
  have hreal : ∃ᶠ t : ℝ in 𝓝[≠] 0, F t = G t := .of_forall hr
  rw [frequently_iff_seq_forall] at hreal ⊢
  obtain ⟨xs, hx, heq⟩ := hreal
  refine ⟨fun n => (xs n : ℂ), ?_, heq⟩
  rw [tendsto_nhdsWithin_iff] at hx ⊢
  constructor
  · exact (Complex.continuous_ofReal.tendsto 0).comp hx.1
  · simpa using hx.2

/-- Equation (2) verified on real tilts gives the same identity at every
complex tilt. -/
theorem slice_continuation (P : ℂ[X]) (V : ℝ[X]) (x : ℝ) (C : ℂ)
    (hreal : ∀ y : ℝ, slicePair P x y = C * gaussianShift V y) (y : ℂ) :
    slicePair P x y = C * gaussianShift V y :=
  congrFun (entire_eq_of_real (differentiable_slicePair P x)
    ((differentiable_gaussianShift V).const_mul C) hreal) y

/-- The real-frequency integral used after completing the square. -/
@[expose] noncomputable def weightedFourier (V : ℝ[X]) (v k : ℝ) : ℂ :=
  ∫ q : ℝ, Complex.exp (-(q : ℂ)^2) * ((V.eval (q-v) : ℝ) : ℂ) *
    Complex.exp (((k*q : ℝ) : ℂ) * I)

/-- Translating by the real part of a complex tilt and completing the square
leaves a real-frequency transform of a nonnegative density when `V ≥ 0`. -/
theorem gaussianShift_at (V : ℝ[X]) (v s : ℝ) :
    gaussianShift V ((v : ℂ) + s*I) = Complex.exp ((s : ℂ)^2) * weightedFourier V v (-2*s) := by
  rw [gaussianShift, weightedFourier, ← integral_const_mul]
  rw [← integral_add_right_eq_self (fun q : ℝ => Complex.exp ((s : ℂ)^2) *
    (Complex.exp (-(q : ℂ)^2) * ((V.eval (q-v) : ℝ) : ℂ) *
      Complex.exp ((((-2*s)*q : ℝ) : ℂ) * I))) v]
  apply integral_congr_ae
  filter_upwards with p
  simp only [add_sub_cancel_right, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  have e : -((p:ℂ)+((v:ℂ)+s*I))^2 =
      (s:ℂ)^2 + (-((p:ℂ)+v)^2 + (-2*(s:ℂ)*((p:ℂ)+v))*I) := by
    ring_nf
    simp [Complex.I_sq]
  rw [e, Complex.exp_add, Complex.exp_add]
  ring

/-- A root of the wavefunction polynomial gives a genuine real-frequency
zero of the shifted Gaussian-weighted slice. -/
theorem weightedFourier_zero (P : ℂ[X]) (V : ℝ[X]) (x u v : ℝ) {C : ℂ} (hC : C ≠ 0)
    (hreal : ∀ y : ℝ, slicePair P x y = C * gaussianShift V y)
    (hroot : P.eval ((u : ℂ) + v*I) = 0) : weightedFourier V v (-2*(x-u)) = 0 := by
  have h := slice_continuation P V x C hreal ((v : ℂ) + (x-u)*I)
  have harg : (x : ℂ) + I*((v : ℂ) + (x-u)*I) = (u : ℂ) + v*I := by
    ring_nf
    simp [Complex.I_sq]
  rw [slicePair, harg, hroot, zero_mul] at h
  have hz := (mul_eq_zero.mp h.symm).resolve_left hC
  rw [← Complex.ofReal_sub, gaussianShift_at] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _)

private lemma slicePair_at_imaginary_tilt (P : ℂ[X]) (x t : ℝ) :
    slicePair P x (-(t:ℂ)*I) =
      P.eval ((x+t : ℝ) : ℂ) * star (P.eval ((x-t : ℝ) : ℂ)) := by
  have h : I * (-(t:ℂ)*I) = t := by ring_nf; simp
  rw [slicePair, h]
  push_cast
  have hmap := Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) (((x-t : ℝ) : ℂ))
  simpa using congrArg (fun z => P.eval ((x : ℂ)+t) * z) hmap

/-- The ordinary real inverse Fourier slice already suffices. The argument
first continues it from purely imaginary tilts, so real tilt identities do
not need to be supplied independently. Here the real lag is `2*t`. -/
theorem slice_of_real_fourier_inversion (P : ℂ[X]) (V : ℝ[X]) (x : ℝ) (C : ℂ)
    (hinv : ∀ t : ℝ, Complex.exp (-(t:ℂ)^2) *
        (P.eval ((x+t : ℝ) : ℂ) * star (P.eval ((x-t : ℝ) : ℂ))) =
        C * weightedFourier V 0 (2*t)) (z : ℂ) :
    slicePair P x z = C * gaussianShift V z := by
  let F := fun y : ℂ => slicePair P x (-y*I)
  let G := fun y : ℂ => C * gaussianShift V (-y*I)
  have hF : Differentiable ℂ F := (differentiable_slicePair P x).comp (by fun_prop)
  have hG : Differentiable ℂ G := ((differentiable_gaussianShift V).comp
    (show Differentiable ℂ (fun y : ℂ => -y*I) by fun_prop)).const_mul C
  have ht (t : ℝ) : F t = G t := by
    dsimp [F, G]
    rw [slicePair_at_imaginary_tilt]
    have hg := gaussianShift_at V 0 (-t)
    simp only [ofReal_zero, ofReal_neg, zero_add, neg_sq, neg_mul_neg] at hg
    rw [hg, ← mul_assoc, mul_comm C, mul_assoc, ← hinv t, ← mul_assoc, ← Complex.exp_add]
    simp
  have h := congrFun (entire_eq_of_real hF hG ht) (z*I)
  have hz : -(z*I)*I=z := by rw [neg_mul, mul_assoc, I_mul_I]; ring
  simpa only [F, G, hz] using h

/-- The actual positive real density, before normalization. -/
@[expose] noncomputable def density (V : ℝ[X]) (v q : ℝ) : ℝ := Real.exp (-q^2) * V.eval (q-v)

theorem integrable_gaussian_eval (V : ℝ[X]) :
    Integrable (fun q : ℝ => Real.exp (-(q^2)) * V.eval q) := by
  induction V using Polynomial.induction_on' with
  | add P Q hp hq => simpa [mul_add, Pi.add_def] using hp.add hq
  | monomial n c =>
    have hn := integrable_rpow_mul_exp_neg_mul_sq (b:=1) zero_lt_one
      (s := (n:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1:ℝ) < (n:ℝ))
    simpa [mul_comm, mul_left_comm, mul_assoc] using hn.const_mul c

theorem integrable_density (V : ℝ[X]) (v : ℝ) : Integrable (density V v) := by
  refine (integrable_gaussian_eval (V.comp (Polynomial.X - Polynomial.C v))).congr ?_
  filter_upwards with q
  simp only [density, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

theorem continuous_density (V : ℝ[X]) (v : ℝ) : Continuous (density V v) := by
  unfold density
  fun_prop

/-- The Fourier-zero measure, normalized by its actual total mass. -/
@[expose] noncomputable def sliceMeasure (V : ℝ[X]) (v : ℝ) : Measure ℝ :=
  volume.withDensity fun q => ENNReal.ofReal (density V v q / ∫ t, density V v t)

theorem density_nonneg (V : ℝ[X]) (v : ℝ) (hV : ∀ q, 0 ≤ V.eval q) :
    0 ≤ density V v := fun _ => mul_nonneg (Real.exp_pos _).le (hV _)

theorem density_mass_pos (V : ℝ[X]) (v : ℝ) (hV : ∀ q, 0 ≤ V.eval q)
    (hV0 : V ≠ 0) : 0 < ∫ q, density V v q := by
  obtain ⟨y,hy⟩ : ∃ y : ℝ, V.eval y ≠ 0 := by
    by_contra! h
    exact hV0 (Polynomial.funext (by simpa using h))
  apply integral_pos_of_integrable_nonneg_nonzero (x := y+v) (continuous_density V v)
    (integrable_density V v) (density_nonneg V v hV)
  simpa [density, (Real.exp_pos _).ne'] using hy

theorem sliceMeasure_probability (V : ℝ[X]) (v : ℝ) (hV : ∀ q, 0 ≤ V.eval q)
    (hV0 : V ≠ 0) : IsProbabilityMeasure (sliceMeasure V v) := by
  have hm := density_mass_pos V v hV hV0
  constructor
  rw [sliceMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_density V v).div_const _)
      (ae_of_all _ (fun q => div_nonneg (density_nonneg V v hV q) hm.le)), integral_div,
    div_self hm.ne', ENNReal.ofReal_one]

private theorem charFun_sliceMeasure (V : ℝ[X]) (v k : ℝ) (hV : ∀ q, 0 ≤ V.eval q)
    (hV0 : V ≠ 0) : charFun (sliceMeasure V v) k =
      ((∫ q, density V v q : ℝ) : ℂ)⁻¹ * weightedFourier V v k := by
  have hm := density_mass_pos V v hV hV0
  rw [charFun_apply_real, sliceMeasure, integral_withDensity_eq_integral_toReal_smul
    (((continuous_density V v).div_const _).measurable.ennreal_ofReal)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)), weightedFourier, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  rw [ENNReal.toReal_ofReal (div_nonneg (density_nonneg V v hV q) hm.le)]
  simp only [density, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_pow, div_eq_mul_inv]
  ring

/-- A wavefunction root, the real Fourier inversion identity and a nonzero
nonnegative slice produce a probability measure whose characteristic function
vanishes at the frequency used in the strip-width estimate. -/
theorem probability_charFun_zero (P : ℂ[X]) (V : ℝ[X]) (x u v : ℝ) {C : ℂ} (hC : C ≠ 0)
    (hV : ∀ q, 0 ≤ V.eval q) (hV0 : V ≠ 0)
    (hinv : ∀ t : ℝ, Complex.exp (-(t:ℂ)^2) *
        (P.eval ((x+t : ℝ) : ℂ) * star (P.eval ((x-t : ℝ) : ℂ))) =
        C * weightedFourier V 0 (2*t))
    (hroot : P.eval ((u : ℂ) + v*I) = 0) :
    IsProbabilityMeasure (sliceMeasure V v) ∧ charFun (sliceMeasure V v) (2*(x-u)) = 0 := by
  refine ⟨sliceMeasure_probability V v hV hV0, ?_⟩
  have hz := weightedFourier_zero P V x u v hC
    (fun y => slice_of_real_fourier_inversion P V x C hinv y) hroot
  have hchar := charFun_sliceMeasure V v (-2*(x-u)) hV hV0
  rw [hz, mul_zero, neg_mul, charFun_neg] at hchar
  exact (map_eq_zero_iff _ (RingHom.injective _)).mp hchar

open scoped FourierTransform

/-- Real-lag kernel after removing the positive factor `exp(-x²)` from
the Wigner slice of the state `P(x) exp(-x²/2)`. -/
@[expose] noncomputable def lagKernel (P : ℂ[X]) (x t : ℝ) : ℂ :=
  Complex.exp (-(t:ℂ)^2) *
    (P.eval ((x+t : ℝ) : ℂ) * star (P.eval ((x-t : ℝ) : ℂ)))

private lemma integrable_gaussian_eval_complex (Q : ℂ[X]) :
    Integrable (fun t : ℝ => Complex.exp (-(t:ℂ)^2) * Q.eval (t:ℂ)) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hp hq => simpa [mul_add, Pi.add_def] using hp.add hq
  | monomial n c =>
    have hn := integrable_rpow_mul_exp_neg_mul_sq (b:=1) zero_lt_one
      (s := (n:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1:ℝ) < (n:ℝ))
    simpa [mul_comm, mul_left_comm, mul_assoc, Complex.ofReal_exp] using hn.ofReal.const_mul c

private lemma integrable_lagKernel (P : ℂ[X]) (x : ℝ) : Integrable (lagKernel P x) := by
  let X₀ := Polynomial.C (x:ℂ)
  let Q := P.comp (X₀ + Polynomial.X) *
    (P.map (starRingEnd ℂ)).comp (X₀ - Polynomial.X)
  refine (integrable_gaussian_eval_complex Q).congr ?_
  filter_upwards with t
  simp only [Q, X₀, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, lagKernel, Complex.ofReal_add,
    Complex.ofReal_sub]
  have hmap := Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) (((x-t : ℝ) : ℂ))
  have hh : (P.map (starRingEnd ℂ)).eval ((x:ℂ)-t) = star (P.eval ((x:ℂ)-t)) := by
    simpa using hmap
  rw [hh]

/-- Gaussian-polynomial factorization of the physical-frequency Wigner slice
implies the real inversion identity, with the exact Fourier normalization. -/
theorem inversion_of_wigner_factorization (P : ℂ[X]) (V : ℝ[X]) (x : ℝ) (C : ℂ)
    (hfactor : ∀ p : ℝ, 𝓕 (lagKernel P x) (p / Real.pi) =
      C * ((density V 0 p : ℝ) : ℂ)) (t : ℝ) :
    lagKernel P x t = (C / (Real.pi : ℂ)) * weightedFourier V 0 (2*t) := by
  have hπ := Real.pi_ne_zero
  have hscale (p : ℝ) : 𝓕 (lagKernel P x) p = C * ((density V 0 (Real.pi*p) : ℝ) : ℂ) := by
    simpa [hπ] using hfactor (Real.pi*p)
  have hint : Integrable (𝓕 (lagKernel P x)) := by
    have h := ((integrable_density V 0).comp_mul_left' hπ).ofReal.const_mul C
    exact h.congr (ae_of_all _ fun p => (hscale p).symm)
  have hc : Continuous (lagKernel P x) := by unfold lagKernel; fun_prop
  rw [← (integrable_lagKernel P x).fourierInv_fourier_eq hint hc.continuousAt, Real.fourierInv_eq']
  let g := fun p : ℝ => Complex.exp (-(p:ℂ)^2) * ((V.eval p : ℝ) : ℂ) *
    Complex.exp ((((2*t)*p : ℝ) : ℂ)*I)
  calc
    _ = C * ∫ p : ℝ, g (Real.pi*p) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with p
      rw [hscale]
      simp only [g, density, sub_zero, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_ofNat, RCLike.inner_apply, conj_trivial]
      ring_nf
    _ = _ := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 Real.pi_pos),
        weightedFourier]
      simp [g, Complex.real_smul, div_eq_mul_inv, mul_assoc]

/-- Direct Fourier-transform version of the characteristic-function conclusion.
The assumptions give the nonzero nonnegative polynomial factor of the Wigner
slice and a root of the state polynomial. Fourier inversion is proved here. -/
theorem root_to_probability_charFun (P : ℂ[X]) (V : ℝ[X]) (x u v : ℝ) {C : ℂ} (hC : C ≠ 0)
    (hV : ∀ q, 0 ≤ V.eval q) (hV0 : V ≠ 0)
    (hfactor : ∀ p : ℝ, 𝓕 (lagKernel P x) (p / Real.pi) =
      C * ((density V 0 p : ℝ) : ℂ))
    (hroot : P.eval ((u : ℂ) + v*I) = 0) :
    IsProbabilityMeasure (sliceMeasure V v) ∧ charFun (sliceMeasure V v) (2*(x-u)) = 0 := by
  exact probability_charFun_zero P V x u v (div_ne_zero hC (by exact_mod_cast Real.pi_ne_zero))
    hV hV0 (inversion_of_wigner_factorization P V x C hfactor) hroot

end WignerSlicePolynomial
