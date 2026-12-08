import Campaign.GagatsosDilution

/-! Mass bounds for the equal-weight sum of the width-eight packet and its
reciprocal. The loss in the lower estimate is the geometric-mean overlap
of the two Husimi envelopes, computed exactly mode by mode. -/
noncomputable section
namespace GagatsosCatRootArea
open MeasureTheory Finset Filter GagatsosProductPhase GagatsosFourMode GagatsosGaussianPackets GagatsosDilution
open scoped Topology

abbrev rad : ℝ := Real.sqrt (65/16:ℝ)
private lemma rad_pos : 0<rad := Real.sqrt_pos.mpr (by norm_num)
private abbrev O (d : ℕ) (s : ℝ) (z : Phase d) := ‖coherent (broad d s) z‖

private theorem pointwise (z : ℝ × ℝ) :
    Real.sqrt (‖oneCoherent (packet 8) z‖ * ‖oneCoherent (packet (8:ℝ)⁻¹) z‖) =
      rad⁻¹ * ‖oneCoherent (packet 1) z‖ := by
  have hπ := Real.pi_pos
  let c := Real.sqrt (8/(65*Real.pi))
  have ci : Real.sqrt ((8:ℝ)⁻¹/(Real.pi*(1+(8:ℝ)⁻¹^2)))=c := by
    unfold c; congr 1; field_simp; ring
  have cb : Real.sqrt (8/(Real.pi*(1+(8:ℝ)^2)))=c := by
    unfold c; congr 1; ring
  have cn : 0≤c := Real.sqrt_nonneg _
  have cv : c=rad⁻¹*Real.sqrt (1/(Real.pi*(1+(1:ℝ)^2))) := by
    apply (sq_eq_sq₀ cn (by positivity)).mp
    dsimp only [c,rad]
    rw [Real.sq_sqrt (by positivity),mul_pow,inv_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
    field_simp; ring
  simp only [norm_oneCoherent,husimi_root 8 (by norm_num),husimi_root (8:ℝ)⁻¹ (by norm_num),
    husimi_root 1 (by norm_num),cb,ci]
  rw [show ∀ x y:ℝ, c*x*(c*y)=c^2*(x*y) from fun x y => by ring,←Real.exp_add,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq cn,←Real.exp_half,cv]
  rw [mul_assoc]
  congr 2
  ring

private theorem overlap_value (d : ℕ) (z : Phase d) :
    Real.sqrt (O d 8 z*O d (8:ℝ)⁻¹ z) = rad⁻¹^d*O d 1 z := by
  change Real.sqrt (‖coherent (broad d 8) z‖*‖coherent (broad d (8:ℝ)⁻¹) z‖)=_
  simp only [O,broad,coherent_product,norm_prod]
  rw [←Finset.prod_mul_distrib,Real.sqrt_prod _ (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  simp only [pointwise,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

private theorem lower_point {V : Type*} [SeminormedAddCommGroup V] (x y : V) :
    ‖x‖ + ‖y‖ - 2 * Real.sqrt (‖x‖*‖y‖) ≤ ‖x+y‖ := by
  rcases le_total ‖x‖ ‖y‖ with h | h
  · have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (norm_nonneg x))
    rw [Real.sqrt_mul_self (norm_nonneg _)] at hs
    have n := norm_sub_le (x+y) x
    rw [add_sub_cancel_left] at n
    linarith
  · have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h (norm_nonneg y))
    rw [Real.sqrt_mul_self (norm_nonneg _)] at hs
    have n := norm_sub_le (x+y) y
    rw [add_sub_cancel_right] at n
    linarith

/-- Two-sided estimates from the physical Husimi integrals of the actual cat. -/
theorem bounds (d : ℕ) :
    2*(rad^d-(rad^d)⁻¹) ≤ rootArea (cat d 8) ∧ rootArea (cat d 8) ≤ 2*rad^d := by
  let a := Real.sqrt (8*Real.pi)
  have ha : 0<a := by dsimp [a]; positivity
  have v : ∫ z : Phase d,O d 1 z = a^d := by
    rw [broad_coherent 1 (by norm_num)]
    congr 1
    apply (sq_eq_sq₀ (by positivity) ha.le).mp
    dsimp [a]; rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]; norm_num; ring
  have b : ∫ z : Phase d,O d 8 z = (a*rad)^d := by
    rw [broad_coherent 8 (by norm_num)]
    congr 1
    apply (sq_eq_sq₀ (by positivity) (mul_nonneg ha.le rad_pos.le)).mp
    dsimp [a,rad]; rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num)]; ring
  have c : ∫ z : Phase d,O d (8:ℝ)⁻¹ z = (a*rad)^d := by
    simpa only [broad_coherent _ (by norm_num : 0<(8:ℝ)⁻¹),inv_inv,add_comm (8:ℝ)⁻¹ 8] using
      (show (2*Real.sqrt (Real.pi*(8+(8:ℝ)⁻¹)))^d=(a*rad)^d from (broad_coherent (d:=d) 8 (by norm_num)).symm.trans b)
  have hi (s : ℝ) (hs : 0<s) : Integrable (O d s) := Integrable.of_integral_ne_zero (by
    change (∫ z : Phase d, ‖coherent (broad d s) z‖) ≠ 0; rw [broad_coherent _ hs]; positivity)
  have hab := (hi 8 (by norm_num)).add (hi 8⁻¹ (by norm_num))
  have hv := (hi 1 one_pos).const_mul (2*rad⁻¹^d)
  have hcat : Integrable (fun z => ‖coherent (cat d 8) z‖) := by
    simpa only [Q,Real.sqrt_sq (norm_nonneg _)] using (area_upper d 8 (by norm_num)).1
  have split (z : Phase d) : coherent (cat d 8) z=coherent (broad d 8) z+coherent (broad d (8:ℝ)⁻¹) z :=
    coherent_add _ _ _ (window_product_int d _ z (fun i => overlap_kernel_integrable 8 (by norm_num) _ _))
      (window_product_int d _ z (fun i => overlap_kernel_integrable (8:ℝ)⁻¹ (by norm_num) _ _))
  have upper := integral_mono hcat hab fun z => (split z ▸ norm_add_le _ _)
  have lower := integral_mono (hab.sub hv) hcat fun z => by
    have e := lower_point (coherent (broad d 8) z) (coherent (broad d (8:ℝ)⁻¹) z)
    change O d 8 z+O d (8:ℝ)⁻¹ z-2*Real.sqrt (O d 8 z*O d (8:ℝ)⁻¹ z)≤_ at e
    rw [overlap_value] at e
    simpa only [Pi.sub_apply,Pi.add_apply,split,mul_assoc] using e
  rw [integral_add' (hi 8 (by norm_num)) (hi 8⁻¹ (by norm_num)),b,c] at upper
  rw [integral_sub' hab hv,integral_add' (hi 8 (by norm_num)) (hi 8⁻¹ (by norm_num)),b,c,
    integral_const_mul,v] at lower
  change _≤(∫ z : Phase d, ‖coherent (cat d 8) z‖)/a^d ∧ _/_≤_
  rw [le_div_iff₀ (pow_pos ha _),div_le_iff₀ (pow_pos ha _)]
  rw [inv_pow,mul_pow] at lower
  rw [mul_pow] at upper
  constructor <;> linarith only [lower,upper]

/-- The unnormalized cat's square-root area diverges with dimension. -/
theorem tendsto_atTop : Tendsto (fun d : ℕ => rootArea (cat d 8)) atTop atTop := by
  have hr : 1 < rad := by
    apply (Real.lt_sqrt (by norm_num : (0:ℝ)≤1)).mpr
    norm_num
  have lb (d : ℕ) : rad^d-2 ≤ rootArea (cat d 8) := by
    have pw : 1≤rad^d := one_le_pow₀ hr.le
    have inv : (rad^d)⁻¹≤1 := inv_le_one_of_one_le₀ pw
    linarith only [(bounds d).1,inv,pw]
  apply tendsto_atTop_mono lb
  simpa only [sub_eq_add_neg] using (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_add (tendsto_const_nhds (x:=(-2:ℝ)))

/-- Inverse square-root area vanishes with dimension. -/
theorem inv_tendsto_zero : Tendsto (fun d : ℕ => (rootArea (cat d 8))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_atTop

end GagatsosCatRootArea
