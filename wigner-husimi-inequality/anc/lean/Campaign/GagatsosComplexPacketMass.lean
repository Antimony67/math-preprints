import Campaign.GagatsosComplexPackets

/-! Product Lebesgue integrals of the actual complex Gaussian kernels and
physical Husimi square roots. -/
noncomputable section
namespace GagatsosComplexPackets
open MeasureTheory Complex WignerPostselection
open scoped ComplexConjugate FourierTransform

private lemma centered_nonzero {A B : ℂ} (hA : 0<A.re) (hB : 0<B.re) : prec A B ≠ 0 := by
  have h : 0<(prec A B).re := by simp [prec]; positivity
  intro hz; simp [hz] at h

private theorem cross_slice (A B : ℂ) (hA : 0<A.re) (hB : 0<B.re) (q : ℝ) :
    Integrable (fun p : ℝ => WignerPostselection.cross (packet A) (packet B) q p) := by
  let U := prec A B
  let c := (conj B-A)*q
  have uh : 0<U.re := by dsimp [U,prec]; simp; positivity
  let k := (Real.pi:ℂ)^2/U
  have kh : 0<k.re := by
    dsimp [k]
    rw [←Complex.ofReal_pow,Complex.div_re]
    simp only [Complex.ofReal_im,Complex.ofReal_re,zero_mul,zero_div,add_zero]
    exact div_pos (mul_pos (sq_pos_of_pos Real.pi_pos) uh) (Complex.normSq_pos.mpr (centered_nonzero hA hB))
  have exp_form (p : ℝ) : quad A B q p = -k*p^2 + (-c*Real.pi*I/U)*p + (-U*q^2+c^2/(4*U)) := by
    unfold quad; dsimp [k,c,U]
    field_simp [centered_nonzero hA hB]
    ring_nf; simp [Complex.I_sq]; ring
  simp_rw [cross_value A B hA hB,exp_form]
  exact (integrable_cexp_quadratic kh _ _).const_mul _

theorem cross_integrable (A B : ℂ) (hA : 0<A.re) (hB : 0<B.re) :
    Integrable (fun z : ℝ × ℝ => WignerPostselection.cross (packet A) (packet B) z.1 z.2) := by
  have c : Continuous (fun z : ℝ × ℝ => WignerPostselection.cross (packet A) (packet B) z.1 z.2) := by
    simp_rw [cross_value A B hA hB]; unfold quad; fun_prop (disch := exact centered_nonzero hA hB)
  apply (integrable_prod_iff c.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (cross_slice A B hA hB),Integrable.of_integral_ne_zero ?_⟩
  rw [cross_mass A B hA hB]
  exact inv_ne_zero (norm_ne_zero_iff.mpr (overlap_ne_zero A B hA hB))

theorem cross_plane_mass (A B : ℂ) (hA : 0<A.re) (hB : 0<B.re) :
    (∫ z : ℝ × ℝ, ‖WignerPostselection.cross (packet A) (packet B) z.1 z.2‖)=‖overlap A B‖⁻¹ := by
  exact (integral_prod _ (cross_integrable A B hA hB).norm).trans (cross_mass A B hA hB)

/-- The scalar optical amplitude and the genuine physical Husimi density use
the usual (2π)⁻¹ normalization. -/
theorem sqrt_Q (A : ℂ) (q p : ℝ) :
    Real.sqrt (GagatsosVacuumOne.Q (packet A) q p) = ‖coherent A q p‖/Real.sqrt (2*Real.pi) := by
  unfold GagatsosVacuumOne.Q coherent
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),norm_mul,Complex.norm_real]
  let u := Real.sqrt Real.pi
  have hu : 0<u := Real.sqrt_pos.mpr Real.pi_pos
  have pos : 0<amplitude 1 := by unfold amplitude; rw [Complex.one_re]; positivity
  rw [Real.norm_of_nonneg pos.le,Real.sqrt_mul (by positivity : 0≤2*Real.pi)]
  have aa : amplitude 1 = (Real.sqrt u)⁻¹ := by
    dsimp [amplitude,u]; norm_num [Real.sqrt_div,Real.sqrt_inv]
  rw [aa]; dsimp [u]; ring

private lemma cint (A : ℂ) (hA : 0<A.re) :
    Integrable (fun z : ℝ × ℝ => ‖coherent A z.1 z.2‖) := by
  have c : Continuous (fun z : ℝ × ℝ => ‖coherent A z.1 z.2‖) := by
    simp_rw [coherent_cross,cross_value A 1 hA (by norm_num)]; unfold quad; fun_prop
  apply (integrable_prod_iff c.aestronglyMeasurable).mpr
  constructor
  · apply ae_of_all
    intro q
    simp_rw [coherent_cross]
    have h := (cross_slice A 1 hA (by norm_num) (q/2)).norm
    simpa only [div_eq_inv_mul] using h.comp_mul_left' (show (2*Real.pi)⁻¹≠0 by positivity)
  · apply Integrable.of_integral_ne_zero
    have e := coherent_mass A hA
    change (∫ q : ℝ, ∫ p : ℝ, ‖‖coherent A q p‖‖)≠0
    simp only [Real.norm_of_nonneg (norm_nonneg _)]
    rw [e]
    exact div_ne_zero (by positivity) (norm_ne_zero_iff.mpr (overlap_ne_zero A 1 hA (by norm_num)))

/-- The conjectural sharp Husimi area, before squaring, from genuine product
Lebesgue integration of the physical density. -/
theorem husimi_root_mass (A : ℂ) (hA : 0<A.re) :
    (∫ z : ℝ × ℝ, Real.sqrt (GagatsosVacuumOne.Q (packet A) z.1 z.2)) =
      Real.sqrt (8*Real.pi)/‖overlap A 1‖ := by
  simp_rw [sqrt_Q,integral_div]
  change (∫ z : ℝ × ℝ, ‖coherent A z.1 z.2‖ ∂volume.prod volume)/_ = _
  rw [integral_prod _ (cint A hA),coherent_mass A hA]
  have s : 4*Real.pi/Real.sqrt (2*Real.pi)= Real.sqrt (8*Real.pi) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp; ring
  rw [←s]; ring

/-- Conversion from the actual physical lag integral to Fourier frequency. -/
theorem physical_cross_eq (f g : ℝ→ℂ) (q p : ℝ) :
    GagatsosGaussianPackets.cross f g q p = (1/(Real.pi:ℂ))*WignerPostselection.cross f g q (p/Real.pi) := by
  rw [GagatsosGaussianPackets.cross,WignerPostselection.cross,Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  have e : -2*Real.pi*inner ℝ t (p/Real.pi) = -2*p*t := by
    simp only [RCLike.inner_apply,conj_trivial]; field_simp
  rw [e,smul_eq_mul,mul_comm]

private theorem physical_slice_mass (A B : ℂ) (q : ℝ) :
    (∫ p : ℝ, ‖GagatsosGaussianPackets.cross (packet A) (packet B) q p‖) =
     ∫ p : ℝ, ‖WignerPostselection.cross (packet A) (packet B) q p‖ := by
  let F := fun p : ℝ => ‖WignerPostselection.cross (packet A) (packet B) q p‖
  simp_rw [physical_cross_eq,norm_mul,integral_const_mul]
  change ‖1/(Real.pi:ℂ)‖*(∫ p : ℝ,F (p/Real.pi))=∫ p : ℝ,F p
  simp_rw [div_eq_inv_mul,Measure.integral_comp_inv_mul_left]
  rw [abs_of_pos Real.pi_pos,smul_eq_mul]
  simp [Real.norm_of_nonneg Real.pi_pos.le,Real.pi_ne_zero]

/-- Total variation of the true physical, angular-frequency Wigner kernel. -/
theorem physical_cross_mass (A B : ℂ) (hA : 0<A.re) (hB : 0<B.re) :
    (∫ z : ℝ × ℝ, ‖GagatsosGaussianPackets.cross (packet A) (packet B) z.1 z.2‖)=‖overlap A B‖⁻¹ := by
  have c : Continuous (fun z : ℝ × ℝ => ‖GagatsosGaussianPackets.cross (packet A) (packet B) z.1 z.2‖) := by
    simp_rw [physical_cross_eq,cross_value A B hA hB]; unfold quad; fun_prop
  have hi : Integrable (fun z : ℝ × ℝ => ‖GagatsosGaussianPackets.cross (packet A) (packet B) z.1 z.2‖) := by
    apply (integrable_prod_iff c.aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all; intro q
      simp_rw [physical_cross_eq,norm_mul]
      exact (((cross_slice A B hA hB q).norm.comp_mul_left' (inv_ne_zero Real.pi_ne_zero)).congr
        (ae_of_all _ fun p => by rw [div_eq_inv_mul])).const_mul _
    · apply Integrable.of_integral_ne_zero
      simp only [Real.norm_of_nonneg (norm_nonneg _),physical_slice_mass,cross_mass A B hA hB]
      exact inv_ne_zero (norm_ne_zero_iff.mpr (overlap_ne_zero A B hA hB))
  change (∫ z : ℝ × ℝ, ‖GagatsosGaussianPackets.cross (packet A) (packet B) z.1 z.2‖ ∂volume.prod volume)=_
  rw [integral_prod _ hi]; simp_rw [physical_slice_mass]; exact cross_mass A B hA hB

/-- Disk-coordinate ratio with the genuine physical Wigner and Husimi integrals. -/
theorem physical_siegel_ratio (A B : ℂ) (hA : 0<A.re) (hB : 0<B.re) :
    let m := fun A : ℂ => (∫ z : ℝ × ℝ, Real.sqrt (GagatsosVacuumOne.Q (packet A) z.1 z.2))/Real.sqrt (8*Real.pi)
    ((∫ z : ℝ × ℝ, ‖GagatsosGaussianPackets.cross (packet A) (packet B) z.1 z.2‖)/(m A*m B))^2 =
      ‖1-conj (zeta A)*zeta B‖ := by
  intro m
  have e (C : ℂ) (hC : 0<C.re) : m C=‖overlap C 1‖⁻¹ := by
    dsimp [m]; rw [husimi_root_mass C hC]; field_simp
  rw [physical_cross_mass A B hA hB,e A hA,e B hB,←siegel_overlap_ratio A B hA hB]
  congr 1
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring

end GagatsosComplexPackets

