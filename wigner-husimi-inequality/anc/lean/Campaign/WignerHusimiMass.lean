module

public import Campaign.WignerHusimi
public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Total phase-space mass of the Gaussian-window Husimi distribution. -/
public section
namespace WignerHusimi
open MeasureTheory Complex SchwartzMap
open scoped FourierTransform RealInnerProductSpace SchwartzMap ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem fourier_swap (f g : E → ℂ) (hf : Integrable f) (hg : Integrable g) :
    (∫ p : E, 𝓕 f p*g p) = ∫ t : E, f t*𝓕 g t := by
  have hflip : (innerₗ E).flip = innerₗ E := by ext v w; exact real_inner_comm _ _
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ E)
    Real.continuous_fourierChar (show Continuous (fun z : E×E => ⟪z.1,z.2⟫) by fun_prop) hf hg
  rw [hflip] at h
  exact h

/-- The pointwise Lebesgue Fourier transform of a function in both `L¹` and
`L²` represents Mathlib's Hilbert-space Fourier transform. -/
theorem fourier_ae_hilbert (f : E → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (fun t : E => (𝓕 (h₂.toLp f) : Lp (α:=E) ℂ 2) t) =ᵐ[volume] 𝓕 f := by
  let lf := h₂.toLp f
  have hfc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L:=innerₗ E) Real.continuous_fourierChar
      (show Continuous (fun z : E×E => ⟪z.1,z.2⟫) by fun_prop) h₁
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (𝓕 lf)).locallyIntegrable (by norm_num))
    hfc.locallyIntegrable
  intro g hgs hgc
  have hcg : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hsg : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := hcg.toSchwartzMap hsg
  have hT := congrArg (fun D : 𝓢'(E, ℂ) => D φ) (Lp.fourier_toTemperedDistribution_eq lf)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hT
  calc
    _ = ∫ x : E, (𝓕 φ) x * lf x := by simpa [φ, lf, Complex.real_smul] using hT.symm
    _ = ∫ x : E, f x * 𝓕 (fun x => φ x) x := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      change (𝓕 φ) x * (h₂.toLp f) x = _
      rw [hx, mul_comm]
      rfl
    _ = ∫ p : E, 𝓕 f p * φ p := (fourier_swap f _ h₁ φ.integrable).symm
    _ = _ := by simp [φ, Complex.real_smul, mul_comm]

private theorem lp_inner_mass (f : Lp (α := E) ℂ 2) :
    ((∫ y, ‖f y‖^2 : ℝ) : ℂ) = inner ℂ f f := by
  rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  change ((‖f x‖^2 : ℝ) : ℂ) = f x * (starRingEnd ℂ) (f x)
  rw [Complex.mul_conj, Complex.sq_norm]

/-- Plancherel for the pointwise integral Fourier transform. -/
theorem fourier_square_mass (f : E → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun k => ‖𝓕 f k‖^2) ∧
      (∫ k, ‖𝓕 f k‖^2) = ∫ y, ‖f y‖^2 := by
  have heq := fourier_ae_hilbert f h₁ h₂
  have h := Lp.memLp (𝓕 (h₂.toLp f))
  refine ⟨((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h).congr
      (heq.mono fun _ hx => congrArg (fun y : ℂ => ‖y‖^2) hx), ?_⟩
  apply Complex.ofReal_injective
  calc
    _ = ((∫ k, ‖(𝓕 (h₂.toLp f)) k‖^2 : ℝ) : ℂ) := by
      congr 1
      exact integral_congr_ae (heq.symm.mono fun _ hx => congrArg (fun y : ℂ => ‖y‖^2) hx)
    _ = inner ℂ (𝓕 (h₂.toLp f)) (𝓕 (h₂.toLp f)) := lp_inner_mass _
    _ = inner ℂ (h₂.toLp f) (h₂.toLp f) := Lp.inner_fourier_eq _ _
    _ = _ := by
      rw [← lp_inner_mass]
      congr 1
      exact integral_congr_ae (h₂.coeFn_toLp.mono fun _ hx => congrArg (fun y : ℂ => ‖y‖^2) hx)

@[expose] noncomputable def localized (f : E → ℂ) (a t : E) : ℂ := f t * window a 0 t

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma localized_norm_sq (f : E → ℂ) (a t : E) :
    ‖localized f a t‖^2 = ‖f t‖^2 * Real.exp (-Real.pi*‖t-a‖^2) := by
  rw [localized, norm_mul, mul_pow]
  congr 1
  simp [window, Complex.norm_exp, ← Real.exp_nat_mul]
  ring_nf
  simp [← Complex.ofReal_pow]

private theorem localized_Lp (f : E → ℂ) (h₂ : MemLp f 2) (a : E) :
    Integrable (localized f a) ∧ MemLp (localized f a) 2 := by
  refine ⟨h₂.integrable_mul (window_memLp a 0), ?_⟩
  have hm : AEStronglyMeasurable (localized f a) volume :=
    h₂.aestronglyMeasurable.mul (window_memLp a 0).aestronglyMeasurable
  apply h₂.norm.mono' hm
  filter_upwards with y
  change ‖f y * window a 0 y‖ ≤ ‖f y‖
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  simp [window, Complex.norm_exp]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg Real.pi_pos.le (sq_nonneg _))) (by norm_num)

private lemma overlap_fourier (f : E → ℂ) (a k : E) :
    (∫ t, f t * window a k t) = 𝓕 (localized f a) ((1/2:ℝ) • k) := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with t
  simp only [localized,window, inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,sub_zero,
    real_inner_smul_right,smul_eq_mul]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem husimi_real_formula (f : E → ℂ) (hm : Measurable f) (h₂ : MemLp f 2) (a k : E) :
    (husimi f a k).re = jac E * ‖𝓕 (localized f a) ((1/2:ℝ) • k)‖^2 := by
  rw [husimi_eq f hm h₂,Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re, overlap_fourier]

private theorem measurable_husimi (f : E → ℂ) (hm : Measurable f) (h₂ : MemLp f 2) :
    Measurable (fun ak : E×E => (husimi f ak.1 ak.2).re) := by
  let F := fun z : (E×E)×E => f z.2 * window z.1.1 z.1.2 z.2
  have hf : Measurable F := by dsimp [F,window]; fun_prop
  have hint := (hf.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure E))).measurable
  have heq : (fun ak : E×E => (husimi f ak.1 ak.2).re) =
      fun ak => jac E * ‖∫ t, F (ak,t)‖^2 := by
    funext ak
    rw [husimi_eq f hm h₂, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [heq]
  fun_prop

private theorem marginal (f : E → ℂ) (hm : Measurable f) (h₂ : MemLp f 2) (a : E) :
    Integrable (fun k => (husimi f a k).re) ∧
      (∫ k, (husimi f a k).re) = ∫ t, ‖f t‖^2 * Real.exp (-Real.pi*‖t-a‖^2) := by
  have hloc := localized_Lp f h₂ a
  have hpl := fourier_square_mass (localized f a) hloc.1 hloc.2
  constructor
  · simp_rw [husimi_real_formula f hm h₂]
    exact (hpl.1.comp_smul (by norm_num : (1/2:ℝ) ≠ 0)).const_mul _
  · simp_rw [husimi_real_formula f hm h₂, integral_const_mul]
    rw [Measure.integral_comp_smul_of_nonneg volume (fun z => ‖𝓕 (localized f a) z‖^2)
      (1/2) (hR:=by norm_num), smul_eq_mul, hpl.2]
    simp only [jac,one_div,inv_pow,inv_inv,← mul_assoc, inv_mul_cancel₀ (by positivity : (2:ℝ)^Module.finrank ℝ E ≠ 0),one_mul]
    simp_rw [localized_norm_sq]

/-- The total mass of the Husimi distribution is the squared `L²` norm
of the original state. The integrability assertion is part of the result. -/
theorem husimi_mass (f : E → ℂ) (hm : Measurable f) (h₂ : MemLp f 2) :
    Integrable (fun ak : E×E => (husimi f ak.1 ak.2).re) (volume.prod volume) ∧
      (∫ ak : E×E, (husimi f ak.1 ak.2).re ∂volume.prod volume) = ∫ t, ‖f t‖^2 := by
  let K := fun at' : E×E => ‖f at'.2‖^2 * Real.exp (-Real.pi * ‖at'.2-at'.1‖^2)
  let g := fun t : E => Real.exp (-Real.pi*‖t‖^2)
  have hg1 : (∫ t : E, g t) = 1 := by
    simpa [g,Real.pi_ne_zero] using
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=E) Real.pi_pos
  have hgi : Integrable g := Integrable.of_integral_ne_zero (by rw [hg1]; norm_num)
  have hfi := (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).1 h₂
  have hkm (t : E) : (∫ a : E, K (a,t)) = ‖f t‖^2 := by
    change (∫ a : E, ‖f t‖^2 * g (t-a)) = _
    rw [integral_const_mul, integral_sub_left_eq_self g volume t, hg1, mul_one]
  have hki : Integrable K (volume.prod volume) := by
    have hmK : Measurable K := by dsimp [K]; fun_prop
    rw [integrable_prod_iff' hmK.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun t => ((integrable_comp_sub_left g t).2 hgi).const_mul (‖f t‖^2), ?_⟩
    have hnrm (a t : E) : ‖K (a,t)‖ = K (a,t) := Real.norm_of_nonneg (by dsimp [K]; positivity)
    simpa only [hnrm, hkm] using hfi
  have hi : Integrable (fun ak : E×E => (husimi f ak.1 ak.2).re) (volume.prod volume) := by
    rw [integrable_prod_iff (measurable_husimi f hm h₂).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun a => (marginal f hm h₂ a).1, ?_⟩
    simp only [Real.norm_of_nonneg (husimi_nonnegative f hm h₂ _ _).1]
    exact hki.integral_prod_left.congr (ae_of_all _ fun a => (marginal f hm h₂ a).2.symm)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  simp_rw [(marginal f hm h₂ _).2]
  change (∫ a : E, ∫ t : E, K (a,t)) = _
  rw [← integral_prod K hki, integral_prod_symm _ hki]
  simp_rw [hkm]

/-- No independent measurability assumption is needed on the representative
of the square-integrable class in the mass formula. -/
theorem husimi_mass_of_memLp (f : E → ℂ) (h₂ : MemLp f 2) :
    Integrable (fun ak : E×E => (husimi f ak.1 ak.2).re) (volume.prod volume) ∧
      (∫ ak : E×E, (husimi f ak.1 ak.2).re ∂volume.prod volume) = ∫ t, ‖f t‖^2 := by
  let g := h₂.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[volume] g := h₂.aestronglyMeasurable.ae_eq_mk
  have hrs : (∫ t, ‖g t‖^2) = ∫ t, ‖f t‖^2 :=
    integral_congr_ae (hfg.symm.mono fun _ ht => congrArg (fun z : ℂ => ‖z‖^2) ht)
  rw [husimi_congr_ae hfg, ← hrs]
  exact husimi_mass g h₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable (h₂.ae_eq hfg)

end WignerHusimi
