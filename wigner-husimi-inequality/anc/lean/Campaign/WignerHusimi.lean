module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The squared Gaussian-window overlap as a Gaussian smoothing of the
Fourier-defined pure-state Wigner distribution, in symmetric lag coordinates. -/
public section
namespace WignerHusimi
open MeasureTheory Complex
open scoped RealInnerProductSpace FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable abbrev jac (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
  ((2 : ℝ)^Module.finrank ℝ E)⁻¹

theorem integral_double_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (y : E) : (∫ q : E, g ((2:ℝ) • q-y)) = jac E • ∫ q, g q := by
  rw [Measure.integral_comp_smul_of_nonneg volume (fun q => g (q-y)) 2 (hR := by norm_num),
    integral_sub_right_eq_self]

/-- The change of variables from two independent spatial points to their
midpoint and symmetric lag, including its full-dimensional Jacobian. -/
theorem integral_midpoint_correlation (h : E → ℂ) (hm : Measurable h) (hi : Integrable h) :
    (∫ q : E, ∫ t : E, h (q+t)*star (h (q-t))) =
      jac E • ((‖∫ y, h y‖^2 : ℝ) : ℂ) := by
  let K := fun q y : E => h y * star (h ((2:ℝ) • q - y))
  have meas : Measurable (Function.uncurry K) := by dsimp [K,Function.uncurry]; fun_prop
  have histar : Integrable (fun t => star (h t)) := hi.mono (by fun_prop) (ae_of_all _ (by simp))
  have joint : Integrable (Function.uncurry K) (volume.prod volume) := by
    rw [integrable_prod_iff' meas.aestronglyMeasurable]
    constructor
    · apply ae_of_all
      intro y
      have hsub : Integrable (fun q : E => star (h (q - y))) := by
        have hpres := measurePreserving_add_right volume (-y)
        simpa [Function.comp_def, sub_eq_add_neg] using
          (hpres.integrable_comp histar.aestronglyMeasurable).2 histar
      exact (hsub.comp_smul (by norm_num : (2:ℝ) ≠ 0)).const_mul (h y)
    · have heq (y : E) : (∫ q : E, ‖K q y‖) = ‖h y‖ * (jac E * ∫ u, ‖h u‖) := by
        simp only [K, norm_mul, norm_star, integral_const_mul]
        rw [integral_double_sub (fun u => ‖h u‖) y, smul_eq_mul]
      simp only [Function.uncurry_apply_pair, heq]
      exact hi.norm.mul_const _
  calc
    _ = ∫ q : E, ∫ y : E, K q y := by
      apply integral_congr_ae
      filter_upwards with q
      rw [← integral_add_left_eq_self (K q) q]
      apply integral_congr_ae
      filter_upwards with t
      simp only [K]
      rw [show (2:ℝ) • q-(q+t) = q-t by module]
    _ = ∫ y : E, ∫ q : E, K q y := integral_integral_swap joint
    _ = _ := by
      simp only [K, integral_const_mul, integral_double_sub (fun u => star (h u)), integral_mul_const]
      rw [show (∫ u, star (h u)) = star (∫ u, h u) from integral_conj]
      rw [Complex.real_smul, Complex.real_smul, mul_left_comm, Complex.sq_norm, Complex.star_def, Complex.mul_conj]

/-- Self-dual Gaussian in the Fourier convention `exp(-2π i ⟪t,p⟫)`. -/
@[expose] noncomputable def G (t : E) : ℂ := (Real.exp (-Real.pi*‖t‖^2) : ℝ)

/-- Gaussian window and modulation at position `a` and symmetric-lag
frequency `k`. -/
@[expose] noncomputable def window (a k t : E) : ℂ :=
  Complex.exp (((-Real.pi*‖t-a‖^2/2 : ℝ) : ℂ) -
    ((Real.pi * ⟪t,k⟫ : ℝ) : ℂ) * I)

theorem G_integrable : Integrable (G : E → ℂ) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E)
    (b := (Real.pi:ℂ)) (by simpa using Real.pi_pos) 0 (0:E)
  unfold G
  simpa [Complex.ofReal_exp] using h

theorem window_memLp (a k : E) : MemLp (window a k) 2 := by
  rw [memLp_two_iff_integrable_sq_norm]
  · have h : Integrable fun t : E => Real.exp (-Real.pi*‖t-a‖^2) := by
      have hpres := measurePreserving_add_right volume (-a)
      have hG := G_integrable (E := E)
      simpa [sub_eq_add_neg, G, Function.comp_def, Complex.norm_exp, Complex.mul_re, ← Complex.ofReal_pow] using
        (hpres.integrable_comp hG.norm.aestronglyMeasurable).2 hG.norm
    refine h.congr (ae_of_all _ fun t => ?_)
    simp [window, Complex.norm_exp, ← Real.exp_nat_mul]
    ring_nf
    simp [← Complex.ofReal_pow]
  · unfold window
    fun_prop

/-- Fourier phase with Mathlib's negative sign. -/
@[expose] noncomputable def phase (t p : E) : ℂ :=
  Complex.exp (((-2*Real.pi*⟪t,p⟫ : ℝ):ℂ)*I)

private lemma fourier_phase (f : E → ℂ) (p : E) :
    𝓕 f p = ∫ t : E, phase t p * f t := Real.fourier_eq' f p

theorem fourier_G (p : E) : 𝓕 (G : E → ℂ) p = G p := by
  have h := fourier_gaussian_innerProductSpace (b := (Real.pi:ℂ))
    (by simpa using Real.pi_pos) p
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hg : (G : E → ℂ) = fun v => Complex.exp (-(Real.pi:ℂ) * ‖v‖^2) := by
    funext v
    simp [G, Complex.ofReal_exp]
  rw [hg, h]
  simp only [div_self hπ, Complex.one_cpow, one_mul]
  congr 1
  field_simp

theorem frequency_section (f : E → ℂ) (hi : Integrable f) (k : E) :
    (∫ p : E, 𝓕 f p * G (p-k)) = ∫ t : E, f t * (phase k t * G t) := by
  let g := fun p => G (p-k)
  have hg : Integrable g := by
    have hpres := measurePreserving_add_right volume (-k)
    simpa [g,sub_eq_add_neg, Function.comp_def] using
      (hpres.integrable_comp G_integrable.aestronglyMeasurable).2 (G_integrable (E:=E))
  have hflip : (innerₗ E).flip = innerₗ E := by ext v w; exact real_inner_comm _ _
  have heq := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L:=innerₗ E) Real.continuous_fourierChar (show Continuous (fun z : E×E => ⟪z.1,z.2⟫) by fun_prop) hi hg
  rw [hflip] at heq
  change (∫ p, 𝓕 f p * g p) = ∫ t, f t * 𝓕 g t at heq
  rw [show (∫ p, 𝓕 f p * G (p-k)) = _ from heq]
  apply integral_congr_ae
  filter_upwards with t
  congr 1
  rw [fourier_phase, ← integral_add_right_eq_self (fun p => phase p t * g p) k,
    ← fourier_G t, fourier_phase, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [g,add_sub_cancel_right,phase,inner_add_left]
  rw [show -2*Real.pi*(⟪p,t⟫+⟪k,t⟫) = -2*Real.pi*⟪k,t⟫ + -2*Real.pi*⟪p,t⟫ from by ring,
    Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

/-- Fourier-defined Wigner distribution in the symmetric lag coordinates
`q+t,q-t`. The ordinary half-lag convention rescales frequency by two. -/
@[expose] noncomputable def wigner (f : E → ℂ) (q p : E) : ℂ :=
  𝓕 (fun t => f (q+t)*star (f (q-t))) p

theorem correlation_integrable (f : E → ℂ) (h₂ : MemLp f 2) (q : E) :
    Integrable (fun t => f (q+t)*star (f (q-t))) :=
  (h₂.comp_measurePreserving (measurePreserving_add_left volume q)).integrable_mul
    ((h₂.comp_measurePreserving (volume.measurePreserving_sub_left q)).star)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem window_product (a k q t : E) :
    window a k (q+t) * star (window a k (q-t)) = G (q-a) * (phase k t * G t) := by
  simp only [window, G, phase, Complex.star_def, ← Complex.exp_conj, Complex.ofReal_exp,
    map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  have hplus : q+t-a = (q-a)+t := by abel
  have hminus : q-t-a = (q-a)-t := by abel
  simp only [hplus,hminus,norm_add_sq_real (q-a) t,norm_sub_sq_real (q-a) t,inner_add_left,inner_sub_left,real_inner_comm k t]
  push_cast
  ring

/-- The Gaussian test of each frequency section is integrable after summing
over positions and equals a scaled squared Gaussian-window overlap. -/
theorem iterated_husimi_eq (f : E → ℂ) (hm : Measurable f) (h₂ : MemLp f 2) (a k : E) :
    (∫ q : E, G (q-a) * ∫ p : E, wigner f q p * G (p-k)) =
      jac E • ((‖∫ t : E, f t * window a k t‖^2 : ℝ) : ℂ) := by
  let h := fun t => f t * window a k t
  have hi : Integrable h := h₂.integrable_mul (window_memLp a k)
  have hmeas : Measurable h := hm.mul (by unfold window; fun_prop)
  rw [← integral_midpoint_correlation h hmeas hi]
  apply integral_congr_ae
  filter_upwards with q
  rw [show (∫ p : E, wigner f q p * G (p-k)) = _ from
    frequency_section _ (correlation_integrable f h₂ q) k, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [h,star_mul']
  calc
    _ = (f (q+t)*star (f (q-t)))*(G (q-a)*(phase k t*G t)) := by ring
    _ = _ := by rw [← window_product]; ring

theorem measurable_wigner (f : E → ℂ) (hm : Measurable f) :
    Measurable (fun qp : E×E => wigner f qp.1 qp.2) := by
  let F := fun z : (E×E)×E => phase z.2 z.1.2 * (f (z.1.1+z.2)*star (f (z.1.1-z.2)))
  have hmF : Measurable F := by dsimp [F,phase]; fun_prop
  have hInt := hmF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure E))
  simpa only [wigner, fourier_phase, F] using hInt.measurable

theorem wigner_norm_le (f : E → ℂ) (h₂ : MemLp f 2) (q p : E) :
    ‖wigner f q p‖ ≤ 2*(∫ t, ‖f t‖^2) := by
  have h : Integrable (fun t => ‖f t‖^2) := (memLp_two_iff_integrable_sq_norm h₂.aestronglyMeasurable).1 h₂
  have h1 : Integrable (fun t => ‖f (q+t)‖^2) :=
    ((measurePreserving_add_left volume q).integrable_comp h.1).2 h
  have h2 : Integrable (fun t => ‖f (q-t)‖^2) :=
    ((volume.measurePreserving_sub_left q).integrable_comp h.1).2 h
  apply (Real.norm_fourier_le_integral_norm (fun t => f (q+t)*star (f (q-t))) p).trans
  calc
    _ ≤ ∫ t, ‖f (q+t)‖^2 + ‖f (q-t)‖^2 := by
      apply integral_mono (correlation_integrable f h₂ q).norm (h1.add h2)
      intro t
      simp only [norm_mul, norm_star, Pi.add_apply]
      nlinarith only [sq_nonneg (‖f (q+t)‖-‖f (q-t)‖), sq_nonneg ‖f (q+t)‖, sq_nonneg ‖f (q-t)‖]
    _ = _ := by rw [integral_add h1 h2, integral_add_left_eq_self (fun t => ‖f t‖^2),
                      integral_sub_left_eq_self (fun t => ‖f t‖^2)]; ring

/-- Product-space Gaussian convolution. The same Gaussian is used in both
the spatial and symmetric-lag frequency coordinates. -/
@[expose] noncomputable def husimi (f : E → ℂ) (a k : E) : ℂ :=
  ∫ qp : E × E, wigner f qp.1 qp.2 * (G (qp.1-a)*G (qp.2-k)) ∂volume.prod volume

theorem husimi_eq (f : E → ℂ) (hm : Measurable f) (h₂ : MemLp f 2) (a k : E) :
    husimi f a k = jac E • ((‖∫ t : E, f t * window a k t‖^2 : ℝ) : ℂ) := by
  have gi (a : E) : Integrable (fun t => G (t-a)) := by
    have hs := measurePreserving_add_right volume (-a)
    simpa [sub_eq_add_neg, Function.comp_def] using
      (hs.integrable_comp G_integrable.aestronglyMeasurable).2 (G_integrable (E:=E))
  have habs := ((gi a).mul_prod (gi k)).bdd_mul
    (measurable_wigner f hm).aestronglyMeasurable (ae_of_all _ fun qp => wigner_norm_le f h₂ qp.1 qp.2)
  rw [husimi,integral_prod _ habs, ← iterated_husimi_eq f hm h₂ a k]
  apply integral_congr_ae
  filter_upwards with q
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  ring

/-- In particular all values of the convolution are real and nonnegative. -/
theorem husimi_nonnegative (f : E → ℂ) (hm : Measurable f) (h₂ : MemLp f 2) (a k : E) :
    0 ≤ (husimi f a k).re ∧ (husimi f a k).im = 0 := by
  rw [husimi_eq f hm h₂]
  rw [Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg (by dsimp [jac]; positivity) (sq_nonneg _), rfl⟩

/-- Equal almost everywhere input signals give identical Wigner values
at every phase-space point. -/
theorem wigner_congr_ae {f g : E → ℂ} (hfg : f =ᵐ[volume] g) (q p : E) :
    wigner f q p = wigner g q p := by
  apply Real.fourier_congr_ae _ p
  filter_upwards [(measurePreserving_add_left volume q).quasiMeasurePreserving.ae hfg,
      (volume.measurePreserving_sub_left q).quasiMeasurePreserving.ae hfg] with t ht ht'
  rw [ht,ht']

theorem husimi_congr_ae {f g : E → ℂ} (hfg : f =ᵐ[volume] g) :
    husimi f = husimi g := by
  funext a k
  unfold husimi
  simp_rw [wigner_congr_ae hfg]

/-- The pointwise identity for an arbitrary representative of an `L²` class. -/
theorem husimi_eq_of_memLp (f : E → ℂ) (h₂ : MemLp f 2) (a k : E) :
    husimi f a k = jac E • ((‖∫ t : E, f t * window a k t‖^2 : ℝ) : ℂ) := by
  let g := h₂.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[volume] g := h₂.aestronglyMeasurable.ae_eq_mk
  rw [husimi_congr_ae hfg, husimi_eq g h₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    (h₂.ae_eq hfg)]
  have hwin : (∫ t, g t * window a k t) = ∫ t, f t * window a k t :=
    integral_congr_ae (hfg.symm.mono fun t ht => congrArg (· * window a k t) ht)
  rw [hwin]

end WignerHusimi
