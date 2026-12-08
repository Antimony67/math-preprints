module

public import Campaign.WignerContinuousRepresentative
import Mathlib.Tactic.Positivity

/-! Compactness of the actual Wigner negative region controls absolute
integrability through the Husimi mass. No initial Wigner integrability or
wavefunction continuity is assumed. -/
public section
namespace WignerHusimi
open MeasureTheory MeasureTheory.Measure Set Filter Complex
open scoped FourierTransform RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem wigner_im_zero (f : E → ℂ) (q p : E) : (wigner f q p).im=0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [wigner,Real.fourier_eq',← integral_conj]
  rw [← integral_neg_eq_self (fun t : E => Complex.exp ((↑(-2*Real.pi*⟪t,p⟫) : ℂ)*I) •
    (f (q+t)*star (f (q-t)))) volume]
  apply integral_congr_ae
  filter_upwards with t
  simp only [inner_neg_left,smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_I,
    Complex.conj_ofReal, Complex.star_def, RingHomCompTriple.comp_apply,
    sub_neg_eq_add, ← sub_eq_add_neg,  mul_neg]
  congr 1
  · push_cast; ring_nf
  · simp [mul_comm]

@[expose] noncomputable def productKernel (z : E × E) : ℝ :=
  Real.exp (-Real.pi*‖z.1‖^2) * Real.exp (-Real.pi*‖z.2‖^2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma kernel_sub_swap (x y : E×E) : productKernel (x-y) = productKernel (y-x) := by
  unfold productKernel
  simp only [Prod.fst_sub,Prod.snd_sub,norm_sub_rev x.1 y.1,norm_sub_rev x.2 y.2]

private lemma kernel_mass : (∫ z : E×E, productKernel z ∂volume.prod volume) = 1 := by
  have h : (∫ x : E, Real.exp (-Real.pi*‖x‖^2)) = 1 := by
    simpa [Real.pi_ne_zero] using GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=E) Real.pi_pos
  change (∫ z : E×E, Real.exp (-Real.pi*‖z.1‖^2) * Real.exp (-Real.pi*‖z.2‖^2) ∂volume.prod volume) = 1
  rw [integral_prod_mul (fun x : E => Real.exp (-Real.pi*‖x‖^2)) (fun x : E => Real.exp (-Real.pi*‖x‖^2)), h,one_mul]

@[expose] noncomputable def realSmoothing (P : E×E → ℝ) (z : E×E) :=
  ∫ y, P y * productKernel (y-z) ∂volume.prod volume

private noncomputable abbrev μ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (E×E) := (volume : Measure E).prod (volume : Measure E)

private lemma translated_kernel_integrable (z : E×E) :
    Integrable (fun y => productKernel (y-z)) (μ E) := by
  have hi := Integrable.of_integral_ne_zero (by simpa only [kernel_mass] using one_ne_zero :
    (∫ v : E×E, productKernel v ∂μ E) ≠ 0)
  simpa [Function.comp_def, sub_eq_add_neg] using
    ((measurePreserving_add_right (μ E) (-z)).integrable_comp hi.1).2 hi

private lemma sm_slice {P : E×E → ℝ} (hm : Measurable P) {M : ℝ} (hb : ∀ y, |P y|≤M)
    (z : E×E) : Integrable (fun y => P y*productKernel (y-z)) (μ E) :=
  (translated_kernel_integrable z).bdd_mul hm.aestronglyMeasurable (ae_of_all _ fun y => hb y)

private theorem smooth_iff {P : E×E → ℝ} (hm : Measurable P) (hn : ∀ y, 0 ≤ P y)
    {M : ℝ} (hb : ∀ y, |P y| ≤ M) : Integrable (realSmoothing P) (μ E) ↔ Integrable P (μ E) := by
  let K := fun v : (E×E)×(E×E) => P v.2 * productKernel (v.2-v.1)
  have hmK : Measurable K := by dsimp [K,productKernel]; fun_prop
  have hnorm (z y : E×E) : ‖K (z,y)‖ = K (z,y) :=
    Real.norm_of_nonneg (mul_nonneg (hn _) (by dsimp [productKernel]; positivity))
  have hs (y : E×E) : (∫ z, K (z,y) ∂μ E) = P y := by
    change (∫ z, P y * productKernel (y-z) ∂μ E) = _
    simp_rw [kernel_sub_swap y]
    rw [integral_const_mul,integral_sub_right_eq_self productKernel y,kernel_mass,mul_one]
  have hf : Integrable K ((μ E).prod (μ E)) ↔ Integrable (realSmoothing P) (μ E) := by
    rw [integrable_prod_iff hmK.aestronglyMeasurable]
    simp only [hnorm]
    exact and_iff_right (ae_of_all _ (sm_slice hm hb))
  rw [← hf,integrable_prod_iff' hmK.aestronglyMeasurable]
  simp only [hnorm,hs]
  apply and_iff_right
  apply ae_of_all
  intro y
  change Integrable (fun z => P y * productKernel (y-z)) (μ E)
  simp_rw [kernel_sub_swap y]
  exact (translated_kernel_integrable y).const_mul _

theorem realSmoothing_wigner (f : E → ℂ) (h₂ : MemLp f 2) (z : E×E) :
    realSmoothing (fun y : E×E => (wigner f y.1 y.2).re) z = (husimi f z.1 z.2).re := by
  let g := h₂.aestronglyMeasurable.mk f
  have heq := h₂.aestronglyMeasurable.ae_eq_mk
  have hm : Measurable (fun y : E×E => wigner f y.1 y.2) := by
    simp_rw [wigner_congr_ae heq]
    exact measurable_wigner g h₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hkernel (y : E×E) : G (y.1-z.1)*G (y.2-z.2) = (productKernel (y-z):ℂ) := by
    unfold G productKernel
    rw [Complex.ofReal_mul]
    rfl
  have hi : Integrable (fun y : E×E => wigner f y.1 y.2 * (productKernel (y-z):ℂ)) (μ E) :=
    (translated_kernel_integrable z).ofReal.bdd_mul hm.aestronglyMeasurable
      (ae_of_all _ fun y => wigner_norm_le f h₂ y.1 y.2)
  unfold husimi realSmoothing
  simp_rw [hkernel]
  have hre := integral_re hi
  change (∫ y : E×E, (wigner f y.1 y.2 * (productKernel (y-z):ℂ)).re ∂μ E) =
    (∫ y : E×E, wigner f y.1 y.2 * (productKernel (y-z):ℂ) ∂μ E).re at hre
  rw [← hre]
  apply integral_congr_ae
  filter_upwards with y
  simp [Complex.mul_re]

/-- Actual Wigner integrability for every square-integrable state whose
strict negativity set is bounded in product phase space. -/
theorem wigner_integrable_of_bounded_negativity (f : E → ℂ) (h₂ : MemLp f 2)
    (hb : Bornology.IsBounded {y : E×E | (wigner f y.1 y.2).re < 0}) :
    Integrable (fun y : E×E => wigner f y.1 y.2) (volume.prod volume) := by
  let W := fun y : E×E => (wigner f y.1 y.2).re
  let M := 2 * ∫ t, ‖f t‖^2
  have hM : 0≤M := by dsimp [M]; positivity
  have hW (y : E×E) : |W y|≤M := (Complex.abs_re_le_norm _).trans (wigner_norm_le f h₂ _ _)
  have hmW : Measurable W := by
    unfold W
    simp_rw [wigner_congr_ae h₂.aestronglyMeasurable.ae_eq_mk]
    exact Complex.continuous_re.measurable.comp
      (measurable_wigner _ h₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
  let P := fun y => max (W y) 0
  let N := fun y => max (-W y) 0
  have hmP : Measurable P := hmW.max measurable_const
  have hmN : Measurable N := hmW.neg.max measurable_const
  have p0 (y : E×E) : 0 ≤ P y := le_max_right _ _
  have n0 (y : E×E) : 0 ≤ N y := le_max_right _ _
  have bp (y : E×E) : |P y|≤M := by rw [abs_of_nonneg (p0 _)]; exact max_le ((le_abs_self _).trans (hW y)) hM
  have bn (y : E×E) : |N y|≤M := by rw [abs_of_nonneg (n0 _)]; exact max_le ((neg_le_abs _).trans (hW y)) hM
  have iN : Integrable N (μ E) := by
    let S := {y : E×E | W y<0}
    have hs : Function.support N ⊆ S := by intro y hy; by_contra! hn; exact hy (max_eq_right (by simpa [S] using hn))
    exact (integrableOn_iff_integrable_of_support_subset hs).1
      (Measure.integrableOn_of_bounded hb.measure_lt_top.ne hmN.aestronglyMeasurable
        (ae_of_all _ fun y => bn y))
  have hwsm : Integrable (realSmoothing W) (μ E) := by
    have eq := funext (realSmoothing_wigner f h₂)
    rw [eq]
    exact (husimi_mass_of_memLp f h₂).1
  have id (y : E×E) : W y+N y=P y := by dsimp [N,P]; rcases le_total (W y) 0 <;> simp_all
  have hs (z : E×E) : realSmoothing W z + realSmoothing N z = realSmoothing P z := by
    rw [realSmoothing,realSmoothing,realSmoothing,← integral_add (sm_slice hmW hW z) (sm_slice hmN bn z)]
    simp_rw [← add_mul,id]
  have iP := (smooth_iff hmP p0 bp).1
    ((hwsm.add ((smooth_iff hmN n0 bn).2 iN)).congr (ae_of_all _ hs))
  have iW : Integrable W (μ E) := (iP.sub iN).congr
    (ae_of_all _ fun y => by change P y-N y=W y; linarith [id y])
  exact iW.ofReal.congr (ae_of_all _ fun y => Complex.ext rfl (wigner_im_zero f y.1 y.2).symm)

/-- Compact negativity supplies the hypothesis of the rank-one reconstruction. -/
theorem continuous_representative_of_bounded_negativity (f : E → ℂ) (h₂ : MemLp f 2)
    (hb : Bornology.IsBounded {y : E×E | (wigner f y.1 y.2).re < 0}) :
    ∃ F : E → ℂ, Continuous F ∧ Tendsto F (cocompact E) (𝓝 0) ∧ f =ᵐ[volume] F :=
  exists_continuous_representative f h₂ (wigner_integrable_of_bounded_negativity f h₂ hb)

end WignerHusimi
