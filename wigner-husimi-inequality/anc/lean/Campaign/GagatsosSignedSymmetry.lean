import Campaign.GagatsosGrowingDimension

/-! Frequency reversal of the genuine Wigner field, and continuous dependence of
the measured Husimi amplitude on the real mixing parameter. -/
noncomputable section
namespace GagatsosSignedSymmetry
open MeasureTheory Complex Filter GagatsosProductPhase GagatsosFourMode GagatsosDilution
open scoped Topology ComplexConjugate
variable {d:ℕ}

def reflection (d:ℕ) : Phase d ≃ᵐ Phase d :=
  MeasurableEquiv.piCongrRight (fun _ : Fin d => (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ))
private theorem reflection_apply (z:Phase d) (i:Fin d) : reflection d z i=((z i).1,-(z i).2) := rfl
theorem reflection_preserving (d:ℕ) : MeasurePreserving (reflection d) volume volume :=
  volume_preserving_pi (fun _ : Fin d => (MeasurePreserving.id (volume:Measure ℝ)).prod (volume.measurePreserving_neg (G:=ℝ)))

theorem wigner_conjugate (f:Position d→ℂ) (z:Phase d) :
    wigner (fun x=>conj (f x)) z = conj (wigner f (reflection d z)) := by
  unfold wigner cross
  rw [map_mul,map_pow,map_div₀,map_one,Complex.conj_ofReal,←integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [lag,reflection_apply,Complex.star_def,map_mul,map_prod,Complex.conj_conj]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1; push_cast; ring

private theorem signed_conj (d:ℕ) (s t:ℝ) (x:Position d) :
    signedWave d s (-t) x=conj (signedWave d s t x) := by
  have b (u:ℝ) : conj (broad d u x)=broad d u x := by
    unfold broad productState GagatsosGaussianPackets.packet
    rw [←Complex.ofReal_prod,Complex.conj_ofReal]
  simp [signedWave,GagatsosDilution.vacuum,cat,map_add,b]

theorem signed_wigner_mass_neg (d:ℕ) (s t:ℝ) :
    (∫z:Phase d,‖wigner (signedWave d s (-t)) z‖) = ∫z:Phase d,‖wigner (signedWave d s t) z‖ := by
  rw [funext (signed_conj d s t)]
  simp_rw [wigner_conjugate,Complex.norm_conj]
  exact (reflection_preserving d).integral_comp (reflection d).measurableEmbedding (fun z:Phase d=>‖wigner (signedWave d s t) z‖)

/-- Positive sign enjoys the Wigner bound of the best sign. -/
theorem positive_lower (d:ℕ) (s t:ℝ) (hs:0<s) :
    t^2*(∫z:Phase d, ‖wigner (cat d s) z‖)-1 ≤ ∫z:Phase d, ‖wigner (signedWave d s t) z‖ := by
  obtain ⟨u,hu,h⟩ := mass_sign (d:=d) s t hs
  rcases hu with h'|h' <;> subst u
  · exact h
  · rwa [signed_wigner_mass_neg] at h

/-- Lipschitz estimate in the actual physical Husimi root mass, with the measured
Gaussian constants retained. -/
theorem rootArea_lipschitz (d:ℕ) (s t u:ℝ) (hs:0<s) :
    |rootArea (signedWave d s t)-rootArea (signedWave d s u)| ≤
      2*|t-u| *(Real.sqrt ((s+s⁻¹)/2))^d := by
  let O (v:ℝ) (z:Phase d) := coherent (broad d v) z
  let A (v:ℝ) (z:Phase d) := coherent (signedWave d s v) z
  have hm (v:ℝ) (hv:0<v) : Integrable (fun z:Phase d=> ‖O v z‖) :=
    Integrable.of_integral_ne_zero (by
      change (∫z:Phase d, ‖coherent (broad d v) z‖) ≠ 0
      rw [broad_coherent (d:=d) _ hv]; positivity)
  have ha (v:ℝ) : Integrable (fun z:Phase d=>‖A v z‖) := (wave_info (d:=d) s v hs).2.2.norm
  have h (z:Phase d) : ‖‖A t z‖-‖A u z‖‖ ≤ |t-u| *(‖O s z‖+‖O s⁻¹ z‖) := by
    have e : A t z-A u z=((t-u:ℝ):ℂ)*I*(O s z+O s⁻¹ z) := by
      simp only [A,O,coh_point (d:=d) s _ hs,Complex.ofReal_sub]; ring
    have v := abs_norm_sub_norm_le (A t z) (A u z)
    rw [e,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at v
    exact v.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _))
  have m := norm_integral_le_of_norm_le (((hm s hs).add (hm _ (inv_pos.mpr hs))).const_mul |t-u|) (ae_of_all _ h)
  rw [integral_sub (ha t) (ha u),integral_const_mul,integral_add' (hm s hs) (hm _ (inv_pos.mpr hs))] at m
  have e (v:ℝ) (hv:0<v) : (∫z:Phase d, ‖O v z‖)=(Real.sqrt (8*Real.pi))^d*(Real.sqrt ((v+v⁻¹)/2))^d := by
    rw [←mul_pow]; dsimp only [O]; rw [broad_coherent (d:=d) _ hv]
    congr 1; apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  rw [e s hs,e s⁻¹ (inv_pos.mpr hs),inv_inv,add_comm s⁻¹ s,Real.norm_eq_abs] at m
  have hp : 0<(Real.sqrt (8*Real.pi))^d := by positivity
  unfold rootArea
  rw [←sub_div,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  exact m.trans_eq (by ring)

theorem rootArea_continuous (d:ℕ) (s:ℝ) (hs:0<s) :
    Continuous (fun t:ℝ=>rootArea (signedWave d s t)) := by
  let K : NNReal := ⟨2*(Real.sqrt ((s+s⁻¹)/2))^d, by positivity⟩
  apply LipschitzWith.continuous (K:=K)
  apply LipschitzWith.of_dist_le_mul
  intro t u
  rw [Real.dist_eq,Real.dist_eq]
  exact (rootArea_lipschitz d s t u hs).trans_eq (by change _=(2*(Real.sqrt ((s+s⁻¹)/2))^d)*|t-u|; ring)

theorem coherent_cat (d:ℕ) (s:ℝ) (hs:0<s) (z:Phase d) :
    coherent (cat d s) z=coherent (broad d s) z+coherent (broad d s⁻¹) z := by
  exact coherent_add _ _ _
    (window_product_int d _ z (fun i => GagatsosGaussianPackets.overlap_kernel_integrable s hs _ _))
    (window_product_int d _ z (fun i => GagatsosGaussianPackets.overlap_kernel_integrable _ (inv_pos.mpr hs) _ _))

/-- The norm of t times the undiluted cat fixes the entire affine Husimi path to
within the (unit) vacuum norm, in both directions. -/
theorem rootArea_triangle (d:ℕ) (s t:ℝ) (hs:0<s) (ht:0≤t) :
    t*rootArea (cat d s)-1 ≤ rootArea (signedWave d s t) ∧
    rootArea (signedWave d s t) ≤ 1+t*rootArea (cat d s) := by
  have cI : Integrable (fun z:Phase d=>‖coherent (cat d s) z‖) := by
    simpa only [Q,Real.sqrt_sq (norm_nonneg _)] using (area_upper d s hs).1
  have vI : Integrable (fun z:Phase d=>‖coherent (GagatsosDilution.vacuum d) z‖) :=
    Integrable.of_integral_ne_zero (by change (∫z:Phase d, ‖coherent (broad d 1) z‖) ≠ 0; rw [broad_coherent (d:=d) 1 (by norm_num)]; positivity)
  have sI := (wave_info (d:=d) s t hs).2.2.norm
  have q (z:Phase d) : ‖‖coherent (signedWave d s t) z‖-t*‖coherent (cat d s) z‖‖ ≤
      ‖coherent (GagatsosDilution.vacuum d) z‖ := by
    have e := abs_norm_sub_norm_le (coherent (signedWave d s t) z) ((t:ℂ)*I*coherent (cat d s) z)
    rw [coh_point (d:=d) s t hs,←coherent_cat d s hs,add_sub_cancel_right,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at e
    rw [coh_point (d:=d) s t hs,←coherent_cat d s hs]
    exact e
  have all := norm_integral_le_of_norm_le vI (ae_of_all _ q)
  rw [integral_sub sI (cI.const_mul t),integral_const_mul,Real.norm_eq_abs] at all
  have mass : (∫z:Phase d,‖coherent (GagatsosDilution.vacuum d) z‖)=(Real.sqrt (8*Real.pi))^d := by
    rw [GagatsosDilution.vacuum,broad_coherent (d:=d) 1 (by norm_num)]
    congr 1; apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    norm_num; ring
  rw [mass] at all
  obtain ⟨lo,hi⟩ := abs_le.mp all
  have p : 0<(Real.sqrt (8*Real.pi))^d := by positivity
  unfold rootArea
  constructor
  · apply (le_div_iff₀ p).2
    rw [sub_mul,mul_assoc,div_mul_cancel₀ _ p.ne',one_mul]
    linarith only [lo]
  · apply (div_le_iff₀ p).2
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ p.ne',one_mul]
    linarith only [hi]

end GagatsosSignedSymmetry
