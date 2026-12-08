module

public import Campaign.WignerHusimiMass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Module

/-! An integrable, Fourier-defined, pure-state Wigner distribution gives a
representative of the signal that is continuous and vanishes at infinity. -/
public section
namespace WignerHusimi

open MeasureTheory MeasureTheory.Measure Set Filter Complex SchwartzMap
open scoped FourierTransform SchwartzMap RealInnerProductSpace ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma inverse_swap (f g : E → ℂ) (hf : Integrable f) (hg : Integrable g) :
    (∫ p : E, 𝓕⁻ f p*g p) = ∫ t : E, f t*𝓕⁻ g t := by
  have hflip : (-innerₗ E).flip = -innerₗ E := by ext v w; exact congrArg Neg.neg (real_inner_comm _ _)
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=-innerₗ E)
    Real.continuous_fourierChar (show Continuous (fun z : E×E => -⟪z.1,z.2⟫) by fun_prop) hf hg
  rw [hflip] at h
  exact h

/-- The pointwise inverse Fourier transform recovers an `L¹` function a.e.
when the forward transform is integrable. No continuity of the input is used. -/
theorem inverse_fourier_ae (f : E → ℂ) (hi : Integrable f) (hf : Integrable (𝓕 f)) :
    𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
  have hc : Continuous (𝓕⁻ (𝓕 f)) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ E) Real.continuous_fourierChar
      (show Continuous (fun z : E×E => -⟪z.1,z.2⟫) by fun_prop) hf
  apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable hi.locallyIntegrable
  intro g hgs hgc
  have hcg : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hsg : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := hcg.toSchwartzMap hsg
  calc
    _ = ∫ t : E, 𝓕⁻ (𝓕 f) t * φ t := by simp [φ,Complex.real_smul,mul_comm]
    _ = ∫ p : E, 𝓕 f p * 𝓕⁻ (fun t => φ t) p := inverse_swap _ _ hf φ.integrable
    _ = ∫ t : E, f t * 𝓕 ((𝓕⁻ φ : 𝓢(E,ℂ)) : E → ℂ) t :=
      by simpa only [SchwartzMap.fourierInv_coe] using
        fourier_swap f ((𝓕⁻ φ : 𝓢(E,ℂ)) : E → ℂ) hi (𝓕⁻ φ : 𝓢(E,ℂ)).integrable
    _ = _ := by
      simp only [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
      simp [φ, Complex.real_smul,mul_comm]

/-- The integrated displaced-reflection kernel, with the same frequency and
lag convention as `wigner`. -/
@[expose] noncomputable def reconstruction (f : E → ℂ) (g : E → ℝ) (y : E) : ℂ :=
  ∫ qp : E×E, wigner f qp.1 qp.2 * (phase (qp.1-y) qp.2 * g ((2:ℝ) • qp.1-y))
    ∂volume.prod volume

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma phase_unit (q p : E) : ‖phase q p‖=1 := Complex.norm_exp_ofReal_mul_I _

private lemma reconstruction_meas (f : E → ℂ) (hm : Measurable f) (g : E → ℝ)
    (hg : Continuous g) (y : E) :
    Measurable (fun qp : E×E => wigner f qp.1 qp.2 *
      (phase (qp.1-y) qp.2 * g ((2:ℝ) • qp.1-y))) := by
  apply (measurable_wigner f hm).mul
  unfold phase
  fun_prop

private lemma reconstruction_bound (f : E → ℂ) (g : E → ℝ) {M : ℝ} (hb : ∀ x, |g x| ≤ M)
    (y : E) (qp : E×E) : ‖wigner f qp.1 qp.2 * (phase (qp.1-y) qp.2 * g ((2:ℝ) • qp.1-y))‖
        ≤ ‖wigner f qp.1 qp.2‖*M := by
  simp only [norm_mul,phase_unit,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

theorem reconstruction_continuous (f : E → ℂ) (hm : Measurable f)
    (hw : Integrable (fun qp : E×E => wigner f qp.1 qp.2) (volume.prod volume))
    (g : E → ℝ) (hg : Continuous g) {M : ℝ} (hb : ∀ x, |g x| ≤ M) :
    Continuous (reconstruction f g) := by
  apply continuous_of_dominated (fun y => (reconstruction_meas f hm g hg y).aestronglyMeasurable)
    (fun y => ae_of_all _ (reconstruction_bound f g hb y)) (hw.norm.mul_const M)
  apply ae_of_all
  intro qp
  unfold phase
  fun_prop

theorem reconstruction_vanishes (f : E → ℂ) (hm : Measurable f)
    (hw : Integrable (fun qp : E×E => wigner f qp.1 qp.2) (volume.prod volume))
    (g : E → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) {M : ℝ} (hb : ∀ x, |g x| ≤ M) :
    Tendsto (reconstruction f g) (cocompact E) (𝓝 0) := by
  have hlim (qp : E×E) : ∀ᶠ y in cocompact E, g ((2:ℝ) • qp.1-y)=0 := by
    have hc := hgc.isCompact.image (show Continuous (fun u : E => (2:ℝ) • qp.1-u) by fun_prop)
    filter_upwards [hc.compl_mem_cocompact] with y hy
    by_contra h
    exact hy ⟨(2:ℝ) • qp.1-y, subset_tsupport _ h, by abel⟩
  have : (cocompact E).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← Metric.comap_dist_right_atTop (0:E)]
    infer_instance
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun qp : E×E => ‖wigner f qp.1 qp.2‖*M)
    (Eventually.of_forall fun y : E => (reconstruction_meas f hm g hg y).aestronglyMeasurable)
    (Eventually.of_forall fun y => ae_of_all _ (reconstruction_bound f g hb y))
    (hw.norm.mul_const M) (f := fun _ => (0:ℂ)) (ae_of_all _ fun qp => by
      apply tendsto_const_nhds.congr'
      filter_upwards [hlim qp] with y hy
      simp [hy])
  unfold reconstruction
  simpa only [integral_zero] using h

private noncomputable def backSlice (f : E → ℂ) (q t : E) := 𝓕⁻ (wigner f q) t

private lemma backSlice_eq (f : E → ℂ) (q t : E) :
    backSlice f q t = ∫ p, phase (-t) p * wigner f q p := by
  rw [backSlice,Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with p
  simp [phase, inner_neg_left, real_inner_comm t p,smul_eq_mul]

private lemma backSlice_measurable (f : E → ℂ) (hm : Measurable f) :
    Measurable (fun qt : E×E => backSlice f qt.1 qt.2) := by
  let F := fun z : (E×E)×E => phase (-z.1.2) z.2 * wigner f z.1.1 z.2
  have hF : Measurable F := by
    apply Measurable.mul
    · unfold phase; fun_prop
    · exact (measurable_wigner f hm).comp (measurable_fst.fst.prodMk measurable_snd)
  simpa only [backSlice_eq,F] using
    (hF.stronglyMeasurable.integral_prod_right' (ν:=(volume:Measure E))).measurable

private lemma reindexed_inversion (f : E → ℂ) (hm : Measurable f) (h₂ : MemLp f 2)
    (hw : Integrable (fun qp : E×E => wigner f qp.1 qp.2) (volume.prod volume)) :
    ∀ᵐ y, ∀ᵐ q, backSlice f q (y-q) = f y * star (f ((2:ℝ) • q-y)) := by
  let K := fun qt : E×E => f (qt.1+qt.2) * star (f (qt.1-qt.2))
  have hmK : Measurable K := by dsimp [K]; fun_prop
  have h0 : ∀ᵐ qt : E×E ∂volume.prod volume, backSlice f qt.1 qt.2 = K qt := by
    apply (ae_prod_iff_ae_ae (measurableSet_eq_fun (backSlice_measurable f hm) hmK)).2
    filter_upwards [hw.prod_right_ae] with q hq
    exact inverse_fourier_ae _ (correlation_integrable f h₂ q) hq
  have h1 := (measurePreserving_prod_sub volume volume).quasiMeasurePreserving.ae h0
  have h2 := (measurePreserving_swap (μ:=volume) (ν:=volume)).quasiMeasurePreserving.ae h1
  filter_upwards [ae_ae_of_ae_prod h2] with y hy
  filter_upwards [hy] with q hq
  change backSlice f q (y-q) = f (q+(y-q)) * star (f (q-(y-q))) at hq
  rwa [show q+(y-q)=y from by abel, show q-(y-q)=(2:ℝ) • q-y from by module] at hq

/-- The kernel acts as a rank-one operator on a real continuous bounded test.
The equality holds a.e. before a representative for the signal is selected. -/
theorem reconstruction_rank_one (f : E → ℂ) (hm : Measurable f) (h₂ : MemLp f 2)
    (hw : Integrable (fun qp : E×E => wigner f qp.1 qp.2) (volume.prod volume))
    (g : E → ℝ) (hg : Continuous g) {M : ℝ} (hb : ∀ x, |g x| ≤ M) :
    reconstruction f g =ᵐ[volume] fun y =>
      f y * ((jac E : ℂ) * ∫ u, star (f u) * (g u : ℂ)) := by
  filter_upwards [reindexed_inversion f hm h₂ hw] with y hy
  have hi := (hw.norm.mul_const M).mono' (reconstruction_meas f hm g hg y).aestronglyMeasurable
    (ae_of_all _ (reconstruction_bound f g hb y))
  rw [reconstruction,integral_prod _ hi]
  calc
    _ = ∫ q, backSlice f q (y-q) * (g ((2:ℝ) • q-y) : ℂ) := by
      apply integral_congr_ae
      filter_upwards with q
      rw [backSlice_eq, ← integral_mul_const]
      simp [neg_sub, mul_assoc, mul_comm]
    _ = ∫ q, f y * (star (f ((2:ℝ) • q-y)) * (g ((2:ℝ) • q-y) : ℂ)) :=
      integral_congr_ae (hy.mono fun q hq => by dsimp; rw [hq,mul_assoc]; rfl)
    _ = _ := by rw [integral_const_mul, integral_double_sub (fun u => star (f u)*(g u:ℂ)) y,Complex.real_smul]

private theorem continuous_rep_measurable (f : E → ℂ) (hm : Measurable f) (h₂ : MemLp f 2)
    (hw : Integrable (fun qp : E×E => wigner f qp.1 qp.2) (volume.prod volume)) :
    ∃ F : E → ℂ, Continuous F ∧ Tendsto F (cocompact E) (𝓝 0) ∧ f =ᵐ[volume] F := by
  by_cases hz : f =ᵐ[volume] 0
  · exact ⟨0, continuous_const, tendsto_const_nhds, hz⟩
  obtain ⟨g, hs, hc, hinner⟩ : ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∫ t, g t • f t) ≠ 0 := by
    by_contra! no
    exact hz (ae_eq_zero_of_integral_contDiff_smul_eq_zero (h₂.locallyIntegrable (by norm_num)) no)
  have hconj : (∫ t, star (f t)*(g t:ℂ)) = star (∫ t, (g t) • f t) := by
    rw [← show (∫ t, star ((g t) • f t)) = star (∫ t, (g t) • f t) from integral_conj]
    simp [Complex.real_smul, mul_comm]
  let c := (jac E : ℂ) * ∫ t, star (f t)*(g t:ℂ)
  have hc0 : c ≠ 0 := by
    unfold c
    rw [hconj]
    exact mul_ne_zero (by simp [jac]) (by simpa using hinner)
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.1 (hc.isCompact_range hs.continuous).isBounded
  have hb : ∀ x, |g x| ≤ M := fun x => by simpa using hM (g x) ⟨x,rfl⟩
  refine ⟨fun x => reconstruction f g x * c⁻¹, (reconstruction_continuous f hm hw g hs.continuous hb).mul
    continuous_const, ?_, ?_⟩
  · simpa using (reconstruction_vanishes f hm hw g hs.continuous hc hb).mul_const c⁻¹
  · filter_upwards [reconstruction_rank_one f hm h₂ hw g hs.continuous hb] with x hx
    change reconstruction f g x = f x*c at hx
    rw [hx, mul_assoc, mul_inv_cancel₀ hc0, mul_one]

/-- Every square-integrable pure state with integrable Wigner distribution
admits a continuous representative vanishing at infinity. -/
theorem exists_continuous_representative (f : E → ℂ) (h₂ : MemLp f 2)
    (hw : Integrable (fun qp : E×E => wigner f qp.1 qp.2) (volume.prod volume)) :
    ∃ F : E → ℂ, Continuous F ∧ Tendsto F (cocompact E) (𝓝 0) ∧ f =ᵐ[volume] F := by
  let g := h₂.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[volume] g := h₂.aestronglyMeasurable.ae_eq_mk
  have hwg : Integrable (fun qp : E×E => wigner g qp.1 qp.2) (volume.prod volume) := by
    simpa only [← wigner_congr_ae hfg] using hw
  obtain ⟨F,hc,ht,he⟩ := continuous_rep_measurable g h₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    (h₂.ae_eq hfg) hwg
  exact ⟨F,hc,ht,hfg.trans he⟩

end WignerHusimi
