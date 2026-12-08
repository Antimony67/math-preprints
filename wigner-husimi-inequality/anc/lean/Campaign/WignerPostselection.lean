import Campaign.WignerHusimi
import Campaign.WignerL2Continuity
import Campaign.WignerMultiHalfspace
import Campaign.WignerNegativityL1
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Partial coherent-state conditioning of a pure Wigner distribution,
with arbitrary finite-dimensional real retained and integrated modes. -/
noncomputable section
namespace WignerPostselection
open MeasureTheory MeasureTheory.Measure Complex Filter WignerHusimi
open scoped RealInnerProductSpace FourierTransform

variable {A B : Type*}
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]

abbrev Joint (A B : Type*) := WithLp 2 (A×B)
def pack (x : A) (y : B) : Joint A B := WithLp.toLp 2 (x,y)
def fiber (f : Joint A B → ℂ) (x : A) (y : B) := f (pack x y)
def postselect (f : Joint A B → ℂ) (a k : B) (x : A) : ℂ :=
  ∫ y, fiber f x y * window a k y

def mass {V : Type*} [MeasureSpace V] (g : V → ℂ) : ℝ := ∫ y, ‖g y‖^2
private theorem mass_nonneg {V : Type*} [MeasureSpace V] (g : V → ℂ) : 0 ≤ mass g :=
  integral_nonneg (fun _ => sq_nonneg _)

omit [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [BorelSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B] [BorelSpace B] in
private theorem pair_measurable {f : Joint A B → ℂ} (hm : Measurable f) :
    Measurable (fun v : A×B => fiber f v.1 v.2) :=
  hm.comp (MeasurableEquiv.toLp 2 (A×B)).measurable

theorem fibers_sq_integrable {f : Joint A B → ℂ} (hf : MemLp f 2) :
    Integrable (fun v : A×B => ‖fiber f v.1 v.2‖^2) := by
  have h : MemLp (fun v : A×B => fiber f v.1 v.2) 2 :=
    hf.comp_measurePreserving (WithLp.volume_preserving_toLp A B)
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

theorem fibers_memLp_ae {f : Joint A B → ℂ} (hm : Measurable f) (hf : MemLp f 2) :
    ∀ᵐ x : A, MemLp (fiber f x) 2 := by
  filter_upwards [(fibers_sq_integrable hf).prod_right_ae] with x hx
  exact (memLp_two_iff_integrable_sq_norm
    (((pair_measurable hm).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).2 hx

theorem postselect_congr_ae {f g : Joint A B → ℂ} (he : f =ᵐ[volume] g) (a k : B) :
    postselect f a k =ᵐ[volume] postselect g a k := by
  have h : ∀ᵐ v : A×B ∂volume.prod volume, fiber f v.1 v.2=fiber g v.1 v.2 :=
    (WithLp.volume_preserving_toLp A B).quasiMeasurePreserving.ae he
  filter_upwards [ae_ae_of_ae_prod h] with x hx
  exact integral_congr_ae (hx.mono (fun y hy => congrArg (· * window a k y) hy))

theorem cauchy_sq {F : Type*} [MeasureSpace F] {g h : F → ℂ}
    (hg : MemLp g 2) (hh : MemLp h 2) :
    ‖∫ y, g y*h y‖^2 ≤ mass g*mass h := by
  have ht : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have Hö := integral_mul_norm_le_Lp_mul_Lq ht (by simpa using hg : MemLp g (ENNReal.ofReal 2))
    (by simpa using hh : MemLp h (ENNReal.ofReal 2))
  have hn := norm_integral_le_integral_norm (μ := volume) (fun y => g y*h y)
  simp only [norm_mul] at hn
  have hm : ‖∫ y, g y*h y‖ ≤ Real.sqrt (mass g)*Real.sqrt (mass h) := by
    apply hn.trans
    simpa only [mass,Real.rpow_two,Real.sqrt_eq_rpow] using Hö
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hm 2
  simpa only [mul_pow, Real.sq_sqrt (mass_nonneg _)] using hsq

/-- Conditional wavefunctions are square-integrable for arbitrary
representatives of L² classes. -/
theorem postselect_memLp {f : Joint A B → ℂ} (hf : MemLp f 2) (a k : B) :
    MemLp (postselect f a k) 2 := by
  let g := hf.aestronglyMeasurable.mk f
  have he := hf.aestronglyMeasurable.ae_eq_mk
  have hm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg := hf.ae_eq he
  apply (memLp_congr_ae (postselect_congr_ae he a k)).mpr
  have hmK : Measurable (fun v : A×B => fiber g v.1 v.2 * window a k v.2) :=
    (pair_measurable hm).mul (by unfold window; fun_prop)
  have hpost : Measurable (postselect g a k) := hmK.stronglyMeasurable.integral_prod_right'.measurable
  apply (memLp_two_iff_integrable_sq_norm hpost.aestronglyMeasurable).mpr
  have hmass : Integrable (fun x => mass (fiber g x)) := (fibers_sq_integrable hg).integral_prod_left
  apply (hmass.mul_const (mass (window a k))).mono' (by fun_prop)
  filter_upwards [fibers_memLp_ae hm hg] with x hx
  simpa only [postselect,Real.norm_of_nonneg (sq_nonneg _)] using cauchy_sq hx (window_memLp a k)

def cross (g h : B → ℂ) (q p : B) : ℂ := 𝓕 (fun t => g (q+t)*star (h (q-t))) p

private theorem fourier_kernel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (g : V → ℂ) (p : V) :
    𝓕 g p = ∫ t : V, phase t p * g t := Real.fourier_eq' _ _

private theorem cross_corr_integrable {g h : B → ℂ} (hg : MemLp g 2) (hh : MemLp h 2) (q : B) :
    Integrable (fun t => g (q+t)*star (h (q-t))) :=
  (hg.comp_measurePreserving (measurePreserving_add_left volume q)).integrable_mul
    ((hh.comp_measurePreserving (volume.measurePreserving_sub_left q)).star)

theorem cross_bound {g h : B → ℂ} (hg : MemLp g 2) (hh : MemLp h 2) (q p : B) :
    ‖cross g h q p‖ ≤ mass g + mass h := by
  have hi := cross_corr_integrable hg hh q
  have h₁ := ((measurePreserving_add_left volume q).integrable_comp
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).1).2
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
  have h₂ := ((volume.measurePreserving_sub_left q).integrable_comp
    ((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh).1).2
      ((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh)
  change Integrable (fun t : B => ‖g (q+t)‖^2) at h₁
  change Integrable (fun t : B => ‖h (q-t)‖^2) at h₂
  apply (Real.norm_fourier_le_integral_norm (fun t => g (q+t)*star (h (q-t))) p).trans
  calc
    _ ≤ ∫ t : B, ‖g (q+t)‖^2 + ‖h (q-t)‖^2 := by
      apply integral_mono hi.norm (h₁.add h₂)
      intro t
      change ‖g (q+t)*star (h (q-t))‖ ≤ ‖g (q+t)‖^2+‖h (q-t)‖^2
      simp only [norm_mul,norm_star]
      nlinarith only [sq_nonneg (‖g (q+t)‖-‖h (q-t)‖),sq_nonneg ‖g (q+t)‖,sq_nonneg ‖h (q-t)‖]
    _ = _ := by rw [integral_add h₁ h₂,integral_add_left_eq_self (fun t => ‖g t‖^2),
      integral_sub_left_eq_self (fun t => ‖h t‖^2)]; rfl

private theorem mixed_midpoint (g h : B → ℂ) (gm : Measurable g) (hm : Measurable h)
    (gi : Integrable g) (hi : Integrable h) :
    (∫ q : B, ∫ t : B, g (q+t)*star (h (q-t))) =
      (jac B:ℂ)*((∫ y, g y)*star (∫ y, h y)) := by
  let K := fun q y : B => g y * star (h ((2:ℝ) • q-y))
  have meas : Measurable (Function.uncurry K) := by dsimp [K,Function.uncurry]; fun_prop
  have histar : Integrable (fun y => star (h y)) := hi.mono (by fun_prop) (ae_of_all _ (by simp))
  have joint : Integrable (Function.uncurry K) (volume.prod volume) := by
    rw [integrable_prod_iff' meas.aestronglyMeasurable]
    constructor
    · apply ae_of_all
      intro y
      have hsub : Integrable (fun q : B => star (h (q - y))) := by
        have hpres := measurePreserving_add_right volume (-y)
        simpa [Function.comp_def, sub_eq_add_neg] using
          ((hpres.integrable_comp histar.aestronglyMeasurable).2 histar)
      exact (hsub.comp_smul (by norm_num : (2:ℝ) ≠ 0)).const_mul (g y)
    · have eq (y : B) : (∫ q : B, ‖K q y‖) = ‖g y‖ * (jac B * ∫ t, ‖h t‖) := by
        simp only [K,norm_mul,norm_star,integral_const_mul]
        rw [integral_double_sub (fun t => ‖h t‖) y, smul_eq_mul]
      simp only [Function.uncurry_apply_pair,eq]
      exact gi.norm.mul_const _
  calc
    _ = ∫ q : B, ∫ y : B, K q y := by
      apply integral_congr_ae
      filter_upwards with q
      rw [←integral_add_left_eq_self (K q) q]
      apply integral_congr_ae
      filter_upwards with t
      simp only [K]
      rw [show (2:ℝ) • q-(q+t) = q-t by module]
    _ = ∫ y : B, ∫ q : B, K q y := integral_integral_swap joint
    _ = _ := by
      simp only [K,integral_const_mul,integral_double_sub (fun u => star (h u)),integral_mul_const]
      rw [show (∫ u, star (h u)) = star (∫ u, h u) from integral_conj]
      rw [Complex.real_smul]
      ring

private theorem cross_meas {g h : B → ℂ} (gm : Measurable g) (hm : Measurable h) :
    Measurable (fun v : B×B => cross g h v.1 v.2) := by
  let H := fun v : (B×B)×B => phase v.2 v.1.2 * (g (v.1.1+v.2)*star (h (v.1.1-v.2)))
  have hH : Measurable H := by dsimp [H,phase]; fun_prop
  simpa only [H,cross,fourier_kernel] using hH.stronglyMeasurable.integral_prod_right'.measurable

private theorem translated_G (a : B) : Integrable (fun b => G (b-a)) := by
  have h := measurePreserving_add_right volume (-a)
  simpa [Function.comp_def,sub_eq_add_neg] using
    ((h.integrable_comp (G_integrable (E:=B)).aestronglyMeasurable).2 (G_integrable (E:=B)))

/-- The complex polarized Gaussian Husimi identity on the postselected modes. -/
theorem cross_husimi (g h : B → ℂ) (gm : Measurable g) (hm : Measurable h)
    (g₂ : MemLp g 2) (h₂ : MemLp h 2) (a k : B) :
    (∫ y : B×B, cross g h y.1 y.2 * (G (y.1-a)*G (y.2-k)) ∂volume.prod volume) =
      (jac B:ℂ)*((∫ y, g y*window a k y)*star (∫ y, h y*window a k y)) := by
  let g' := fun y => g y*window a k y
  let h' := fun y => h y*window a k y
  have hwin : Measurable (window a k) := by unfold window; fun_prop
  have hi := ((translated_G a).mul_prod (translated_G k)).bdd_mul
    (cross_meas gm hm).aestronglyMeasurable (ae_of_all _ fun v => cross_bound g₂ h₂ v.1 v.2)
  rw [integral_prod _ hi,←mixed_midpoint g' h' (gm.mul hwin) (hm.mul hwin)
    (g₂.integrable_mul (window_memLp a k)) (h₂.integrable_mul (window_memLp a k))]
  apply integral_congr_ae
  filter_upwards with q
  have eq : (∫ p : B, cross g h q p * (G (q-a)*G (p-k))) =
      G (q-a)*∫ p : B, cross g h q p * G (p-k) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    ring
  rw [eq,show (∫ p : B, cross g h q p * G (p-k)) = _ from
    frequency_section _ (cross_corr_integrable g₂ h₂ q) k,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [g',h',star_mul']
  rw [show g (q+t)*window a k (q+t)*(star (h (q-t))*star (window a k (q-t))) =
      g (q+t)*star (h (q-t))*(window a k (q+t)*star (window a k (q-t))) by ring,
      window_product]
  ring

omit [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
  [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] in
private theorem phase_pack (t q : A) (y k : B) :
    phase (pack t y) (pack q k) = phase t q * phase y k := by
  unfold phase
  rw [←Complex.exp_add]
  congr 1
  change Complex.ofReal (-2*Real.pi*(⟪t,q⟫+⟪y,k⟫))*I = _
  push_cast
  ring

private theorem norm_phase {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (t p : V) : ‖phase t p‖=1 := Complex.norm_exp_ofReal_mul_I _

/-- Fourier decomposition first with respect to the retained lag. -/
theorem split_wigner (f : Joint A B → ℂ) (hf : MemLp f 2)
    (q p : A) (y z : B) :
    wigner f (pack q y) (pack p z) =
      ∫ t : A, phase t p * cross (fiber f (q+t)) (fiber f (q-t)) y z := by
  let Q := pack q y
  let P := pack p z
  let K := fun v : Joint A B => phase v P * (f (Q+v)*star (f (Q-v)))
  have hi : Integrable K := (correlation_integrable f hf Q).bdd_mul
    (show AEStronglyMeasurable (fun v => phase v P) volume by unfold phase; fun_prop)
    (ae_of_all _ (fun v => (norm_phase v P).le))
  have hm := (WithLp.volume_preserving_toLp A B).integrable_comp hi.aestronglyMeasurable
  calc
    _ = ∫ v, K v := fourier_kernel _ _
    _ = ∫ v : A×B, K (WithLp.toLp 2 v) ∂volume.prod volume :=
      ((WithLp.volume_preserving_toLp A B).integral_comp (MeasurableEquiv.toLp 2 (A×B)).measurableEmbedding K).symm
    _ = ∫ t : A, ∫ r : B, K (pack t r) := integral_prod _ (hm.mpr hi)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      rw [cross,fourier_kernel,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with r
      change phase (pack t r) (pack p z)*(fiber f (q+t) (y+r)*star (fiber f (q-t) (y-r))) = _
      rw [phase_pack]
      ring

omit [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [BorelSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B] [BorelSpace B] in
@[fun_prop] theorem fiber_joint_meas {S : Type*} [MeasurableSpace S] {f : Joint A B → ℂ}
    (hm : Measurable f) {x : S → A} {y : S → B} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun v => fiber f (x v) (y v)) := (pair_measurable hm).comp (hx.prodMk hy)

omit [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] in
theorem cross_field_meas {f : Joint A B → ℂ} (hm : Measurable f) (q : A) :
    Measurable (fun z : A×(B×B) =>
      cross (fiber f (q+z.1)) (fiber f (q-z.1)) z.2.1 z.2.2) := by
  let T := fun v : (A×(B×B))×B => phase v.2 v.1.2.2 *
    (fiber f (q+v.1.1) (v.1.2.1+v.2)*star (fiber f (q-v.1.1) (v.1.2.1-v.2)))
  have ht : Measurable T := by dsimp [T,phase]; fun_prop
  simpa only [T,cross,fourier_kernel] using ht.stronglyMeasurable.integral_prod_right'.measurable

private theorem partial_measurable (f : Joint A B → ℂ) (hm : Measurable f) (hf : MemLp f 2)
    (q p : A) (a k : B) :
    (∫ z : B×B, wigner f (pack q z.1) (pack p z.2)* (G (z.1-a)*G (z.2-k)) ∂volume.prod volume) =
      (jac B:ℂ)*wigner (postselect f a k) q p := by
  let C := fun (t : A) (z : B×B) => cross (fiber f (q+t)) (fiber f (q-t)) z.1 z.2
  let V := fun z : B×B => G (z.1-a)*G (z.2-k)
  let K := fun (t : A) (z : B×B) => (phase t p * C t z)*V z
  let L := fun x : A => mass (fiber f x)
  have hL : Integrable L := (fibers_sq_integrable hf).integral_prod_left
  have hLplus : Integrable (fun t => L (q+t)) :=
    ((measurePreserving_add_left volume q).integrable_comp hL.aestronglyMeasurable).mpr hL
  have hLminus : Integrable (fun t => L (q-t)) :=
    ((volume.measurePreserving_sub_left q).integrable_comp hL.aestronglyMeasurable).mpr hL
  have hV : Integrable V (volume.prod volume) := (translated_G a).mul_prod (translated_G k)
  have gm := fibers_memLp_ae hm hf
  have good : ∀ᵐ t : A, MemLp (fiber f (q+t)) 2 ∧ MemLp (fiber f (q-t)) 2 :=
    ((measurePreserving_add_left volume q).quasiMeasurePreserving.ae gm).and
      ((volume.measurePreserving_sub_left q).quasiMeasurePreserving.ae gm)
  have hmeas : Measurable (Function.uncurry K) := by
    have hC := cross_field_meas hm q
    change Measurable (fun z : A×(B×B) => phase z.1 p * C z.1 z.2 *
      (G (z.2.1-a)*G (z.2.2-k)))
    exact ((by unfold phase; fun_prop : Measurable (fun z : A×(B×B) => phase z.1 p)).mul hC).mul
      (by unfold G; fun_prop)
  have joint : Integrable (Function.uncurry K) (volume.prod (volume.prod volume)) := by
    apply ((hLplus.add hLminus).mul_prod hV.norm).mono' hmeas.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae good] with z hz
    change ‖phase z.1 p * C z.1 z.2 * V z.2‖ ≤ (L (q+z.1) + L (q-z.1))*‖V z.2‖
    simp only [norm_mul,norm_phase,one_mul]
    exact mul_le_mul_of_nonneg_right (cross_bound hz.1 hz.2 _ _) (norm_nonneg _)
  calc
    _ = ∫ z : B×B, ∫ t : A, K t z ∂volume ∂volume.prod volume := by
      apply integral_congr_ae
      filter_upwards with z
      rw [split_wigner f hf q p z.1 z.2,←integral_mul_const]
    _ = ∫ t : A, ∫ z : B×B, K t z ∂volume.prod volume := (integral_integral_swap joint).symm
    _ = _ := by
      rw [wigner,fourier_kernel,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [good] with t ht
      have hplus : Measurable (fiber f (q+t)) := (pair_measurable hm).comp
        (measurable_const.prodMk measurable_id)
      have hminus : Measurable (fiber f (q-t)) := (pair_measurable hm).comp
        (measurable_const.prodMk measurable_id)
      have hh := cross_husimi _ _ hplus hminus ht.1 ht.2 a k
      have hk' : (∫ z : B×B, K t z ∂volume.prod volume) =
          phase t p * (∫ z : B×B, C t z * V z ∂volume.prod volume) := by
        dsimp only [K]
        simp only [mul_assoc,integral_const_mul]
      rw [hk',show (∫ z : B×B, C t z * V z ∂volume.prod volume) = _ from hh]
      unfold postselect
      ring

/-- The full partial coherent-state Wigner identity, valid pointwise at every
retained phase-space position even for an arbitrary L² representative. -/
theorem partial_wigner (f : Joint A B → ℂ) (hf : MemLp f 2)
    (q p : A) (a k : B) :
    (∫ z : B×B, wigner f (pack q z.1) (pack p z.2)* (G (z.1-a)*G (z.2-k)) ∂volume.prod volume) =
      (jac B:ℂ)*wigner (postselect f a k) q p := by
  let g := hf.aestronglyMeasurable.mk f
  have he : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  simp_rw [wigner_congr_ae he]
  rw [wigner_congr_ae (postselect_congr_ae he a k)]
  exact partial_measurable g hm (hf.ae_eq he) q p a k

private def weightB (a k : B) (z : B×B) : ℝ :=
  Real.exp (-Real.pi*‖z.1-a‖^2)*Real.exp (-Real.pi*‖z.2-k‖^2)

omit [InnerProductSpace ℝ B] [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] in
private theorem weightB_pos (a k : B) (z : B×B) : 0 < weightB a k z :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem weighted_real (f : Joint A B → ℂ) (hf : MemLp f 2)
    (q p : A) (a k : B) :
    (∫ z : B×B, (wigner f (pack q z.1) (pack p z.2)).re * weightB a k z ∂volume.prod volume) =
      jac B * (wigner (postselect f a k) q p).re := by
  have h := partial_wigner f hf q p a k
  let H := fun z : B×B => (wigner f (pack q z.1) (pack p z.2)).re * weightB a k z
  have he (z : B×B) :
      wigner f (pack q z.1) (pack p z.2) * (G (z.1-a)*G (z.2-k)) = Complex.ofReal (H z) := by
    have hr : wigner f (pack q z.1) (pack p z.2) =
        Complex.ofReal (wigner f (pack q z.1) (pack p z.2)).re :=
      Complex.ext rfl (wigner_im_zero f _ _)
    change _ = Complex.ofReal ((wigner f (pack q z.1) (pack p z.2)).re * weightB a k z)
    nth_rw 1 [hr]
    simp only [G,weightB,Complex.ofReal_mul]
  simp_rw [he] at h
  rw [integral_complex_ofReal] at h
  have hc := congrArg Complex.re h
  simpa only [H,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] using hc

/-- In particular, no new negative point is created in a nonnegative
retained section by conditioning on the other modes. -/
theorem postselect_nonnegative (f : Joint A B → ℂ) (hf : MemLp f 2) (q p : A) (a k : B)
    (hn : ∀ y z : B, 0 ≤ (wigner f (pack q y) (pack p z)).re) :
    0 ≤ (wigner (postselect f a k) q p).re := by
  have h := weighted_real f hf q p a k
  have hp : 0 ≤ jac B*(wigner (postselect f a k) q p).re := by
    rw [←h]
    exact integral_nonneg (fun z => mul_nonneg (hn _ _) (weightB_pos a k z).le)
  exact nonneg_of_mul_nonneg_right hp (by unfold jac; positivity)

/-- Each strictly negative conditional Wigner value has a strictly negative
point of the joint Wigner distribution somewhere above it. -/
theorem negative_witness (f : Joint A B → ℂ) (hf : MemLp f 2) (q p : A) (a k : B)
    (h : (wigner (postselect f a k) q p).re < 0) :
    ∃ y z : B, (wigner f (pack q y) (pack p z)).re < 0 := by
  by_contra! hn
  exact (postselect_nonnegative f hf q p a k hn).not_gt h

/-- Boundedness of the projection of joint negativity passes to every
conditional pure-state Wigner distribution. -/
theorem bounded_negative_postselect (f : Joint A B → ℂ) (hf : MemLp f 2)
    (hb : Bornology.IsBounded {x : A×A | ∃ y z : B, (wigner f (pack x.1 y) (pack x.2 z)).re<0})
    (a k : B) : Bornology.IsBounded {x : A×A | (wigner (postselect f a k) x.1 x.2).re<0} :=
  hb.subset (fun x h => negative_witness f hf x.1 x.2 a k h)

/-- A product coherent overlap is exactly the iterated postselection. -/
theorem nested_overlap (f : Joint A B → ℂ) (hf : MemLp f 2) (q p : A) (a k : B) :
    (∫ t : Joint A B, f t*window (pack q a) (pack p k) t) =
      ∫ x : A, postselect f a k x*window q p x := by
  let H := fun t : Joint A B => f t*window (pack q a) (pack p k) t
  have hI : Integrable H := hf.integrable_mul (window_memLp _ _)
  have hip := ((WithLp.volume_preserving_toLp A B).integrable_comp hI.aestronglyMeasurable).mpr hI
  calc
    _ = ∫ v : A×B, H (WithLp.toLp 2 v) ∂volume.prod volume :=
      ((WithLp.volume_preserving_toLp A B).integral_comp (MeasurableEquiv.toLp 2 (A×B)).measurableEmbedding H).symm
    _ = ∫ x : A, ∫ y : B, H (pack x y) := integral_prod _ hip
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [postselect,←integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      have he : window (pack q a) (pack p k) (pack x y) = window q p x * window a k y := by
        unfold window
        rw [←Complex.exp_add,WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_inner_apply]
        congr 1
        change Complex.ofReal (-Real.pi*(‖x-q‖^2+‖y-a‖^2)/2) -
          Complex.ofReal (Real.pi*(⟪x,p⟫+⟪y,k⟫))*I = _
        push_cast
        ring
      change f (pack x y)*window (pack q a) (pack p k) (pack x y) = _
      rw [he]
      dsimp [fiber]
      ring

/-- Joint Husimi sampling factors exactly through the (unnormalized)
conditional state's Husimi distribution. -/
theorem joint_husimi_eq_postselect (f : Joint A B → ℂ) (hf : MemLp f 2)
    (q p : A) (a k : B) :
    husimi f (pack q a) (pack p k) =
      Complex.ofReal (jac B) * husimi (postselect f a k) q p := by
  rw [husimi_eq_of_memLp f hf,husimi_eq_of_memLp _ (postselect_memLp hf a k),nested_overlap f hf]
  have hj : jac (Joint A B)=jac A*jac B := by
    unfold jac
    rw [(WithLp.linearEquiv 2 ℝ (A×B)).finrank_eq,Module.finrank_prod,pow_add,mul_inv]
  rw [hj]
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring

theorem joint_husimi_zero_iff (f : Joint A B → ℂ) (hf : MemLp f 2)
    (q p : A) (a k : B) :
    husimi f (pack q a) (pack p k)=0 ↔ husimi (postselect f a k) q p=0 := by
  rw [joint_husimi_eq_postselect f hf, mul_eq_zero, or_iff_right]
  exact_mod_cast (show (jac B) ≠ 0 by unfold jac; positivity)

/-- The coherent-state family always has at least one nonzero conditional
state when the joint L² equivalence class is nonzero. -/
theorem exists_nonzero_postselect (f : Joint A B → ℂ) (hf : MemLp f 2) (hn : ¬f =ᵐ[volume] 0) :
    ∃ a k : B, ¬ postselect f a k =ᵐ[volume] 0 := by
  by_contra! h
  have hz (q p : Joint A B) : husimi f q p=0 := by
    rw [husimi_eq_of_memLp f hf]
    have hlin := nested_overlap f hf q.fst p.fst q.snd p.snd
    change (∫ t, f t*window q p t) = _ at hlin
    rw [hlin]
    have h₀ : (∫ x : A, postselect f q.snd p.snd x * window q.fst p.fst x)=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [h q.snd p.snd] with x hx
      change postselect f q.snd p.snd x=0 at hx
      simp [hx]
    simp [h₀]
  have mass := (husimi_mass_of_memLp f hf).2
  simp_rw [hz] at mass
  simp only [Complex.zero_re,integral_zero] at mass
  have ae := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg ‖f t‖)
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)).mp mass.symm
  apply hn
  filter_upwards [ae] with t ht
  change ‖f t‖^2 = 0 at ht
  simpa using ht

/-- Positivity outside a retained cylinder and a zero postselection would
force every exterior joint section to vanish, pointwise. -/
private theorem section_zero (f : Joint A B → ℂ) (hf : MemLp f 2) (q p : A) (a k : B)
    (hc : ∀ y z : B, 0 ≤ (wigner f (pack q y) (pack p z)).re)
    (hz : postselect f a k =ᵐ[volume] 0) :
    ∀ y z : B, (wigner f (pack q y) (pack p z)).re=0 := by
  let W := fun v : B×B => (wigner f (pack q v.1) (pack p v.2)).re
  let H := fun v : B×B => W v * weightB a k v
  have cp : Continuous (fun v : B×B => (pack q v.1,pack p v.2)) :=
    ((WithLp.prod_continuous_toLp 2 A B).comp (continuous_const.prodMk continuous_fst)).prodMk
      ((WithLp.prod_continuous_toLp 2 A B).comp (continuous_const.prodMk continuous_snd))
  have cW : Continuous W := by
    change Continuous (Complex.re ∘ ((fun z : Joint A B × Joint A B => wigner f z.1 z.2) ∘
      (fun v : B×B => (pack q v.1,pack p v.2))))
    exact Complex.continuous_re.comp ((WignerL2Continuity.continuous_wigner f hf).comp cp)
  have cV : Continuous (weightB a k) := by unfold weightB; fun_prop
  have cH : Continuous H := cW.mul cV
  have Hpos (v : B×B) : 0 ≤ H v := mul_nonneg (hc v.1 v.2) (weightB_pos a k v).le
  have gauss (c : B) : Integrable (fun t : B => G (t-c)) := by
    have mp := measurePreserving_add_right volume (-c)
    simpa [Function.comp_def,sub_eq_add_neg] using
      ((mp.integrable_comp (G_integrable (E:=B)).aestronglyMeasurable).mpr (G_integrable (E:=B)))
  have iK := ((gauss a).mul_prod (gauss k)).norm
  have iH : Integrable H (volume.prod volume) := by
    have bound := iK.const_mul (2*∫ t, ‖f t‖^2)
    apply bound.mono' cH.aestronglyMeasurable
    apply ae_of_all
    intro v
    have hW : W v ≤ 2*∫ t, ‖f t‖^2 := (Complex.re_le_norm _).trans (wigner_norm_le f hf _ _)
    have gn : ‖G (v.1-a)*G (v.2-k)‖=weightB a k v := by
      rw [norm_mul]
      simp only [G,weightB,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    change ‖H v‖ ≤ (2*∫ t, ‖f t‖^2)*‖G (v.1-a)*G (v.2-k)‖
    rw [Real.norm_of_nonneg (Hpos v),gn]
    exact mul_le_mul_of_nonneg_right hW (weightB_pos a k v).le
  have hi : (∫ v : B×B, H v ∂volume.prod volume)=0 := by
    change (∫ v : B×B, (wigner f (pack q v.1) (pack p v.2)).re * weightB a k v ∂volume.prod volume)=0
    rw [weighted_real f hf q p a k,wigner_congr_ae hz]
    simp [wigner,Real.fourier_eq]
  have ae := (integral_eq_zero_iff_of_nonneg Hpos iH).mp hi
  have eq := (cH.ae_eq_iff_eq (volume.prod volume) continuous_zero).mp ae
  intro y z
  have hv := congrFun eq (y,z)
  change W (y,z)*weightB a k (y,z)=0 at hv
  exact (mul_eq_zero.mp hv).resolve_right (weightB_pos _ _ _).ne'

/-- Every coherent postselection is nonzero if the joint Wigner negativity
is bounded after projection to a nontrivial retained subsystem. This is
a statement about the L² equivalence classes of the conditional states. -/
theorem postselect_nonzero_of_cylinder [Nontrivial A] (f : Joint A B → ℂ) (hf : MemLp f 2)
    (hn : ¬f =ᵐ[volume] 0)
    (hb : Bornology.IsBounded {x : A×A | ∃ y z : B, (wigner f (pack x.1 y) (pack x.2 z)).re<0})
    (a k : B) : ¬postselect f a k =ᵐ[volume] 0 := by
  intro hzero
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hb
  have hz (q p : A) (hq : R<‖(q,p)‖) : ∀ y z : B, (wigner f (pack q y) (pack p z)).re=0 := by
    apply section_zero f hf q p a k _ hzero
    intro y z
    by_contra! hbad
    exact hq.not_ge (hR (q,p) ⟨y,z,hbad⟩)
  obtain ⟨a',k',hg⟩ := exists_nonzero_postselect f hf hn
  let g := postselect f a' k'
  have gz (q p : A) (hq : R<‖(q,p)‖) : (wigner g q p).re=0 := by
    have he := weighted_real f hf q p a' k'
    simp_rw [hz q p hq,zero_mul] at he
    simp only [integral_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (show (jac B)≠0 by unfold jac; positivity)
  have gb : Bornology.IsBounded {v : A×A | (wigner g v.1 v.2).re<0} := by
    refine isBounded_iff_forall_norm_le.mpr ⟨R,?_⟩
    rintro ⟨q,p⟩ hqp
    by_contra! hq
    exact hqp.ne (gz q p hq)
  obtain ⟨u,hu⟩ := exists_ne (0:A)
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖=1 := by simp [v,norm_smul,hu]
  have hv0 : v≠0 := norm_ne_zero_iff.mp (hv ▸ one_ne_zero)
  obtain ⟨q,p,hd,hw⟩ := WignerMultiHalfspace.real_nonzero_in_every_halfspace g
    (postselect_memLp hf a' k') hg gb v 0 R (Or.inl hv0)
  simp only [inner_zero_left,add_zero] at hd
  have hle := real_inner_le_norm v q
  rw [hv,one_mul] at hle
  exact hw (gz q p ((hd.trans_le hle).trans_le (le_max_left _ _)))

#print axioms postselect_memLp
#print axioms partial_wigner
#print axioms joint_husimi_eq_postselect
#print axioms negative_witness
#print axioms postselect_nonzero_of_cylinder
end WignerPostselection
