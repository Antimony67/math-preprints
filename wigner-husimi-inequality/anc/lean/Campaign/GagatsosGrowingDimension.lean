import Campaign.GagatsosDilution

/-! A single sequence in growing dimension whose physical Husimi area tends to one,
whose physical Wigner L¹ norm diverges, and whose L² distance to vacuum tends to zero. -/
noncomputable section
namespace GagatsosGrowingDimension
open MeasureTheory Filter GagatsosProductPhase GagatsosDilution
open scoped Topology

def atten : ℝ := (Real.sqrt 5)⁻¹
def coeff (d:ℕ) := atten^d
private theorem apos : 0<atten := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
private theorem a2 : atten^2=1/5 := by unfold atten; rw [inv_pow,Real.sq_sqrt (by norm_num)]; norm_num
private theorem a1 : atten<1 := by nlinarith only [a2,apos]
private theorem tpos (d:ℕ) : 0<coeff d := pow_pos apos _
private theorem t_one (d:ℕ) : coeff d ≤ 1 := pow_le_one₀ apos.le a1.le

private theorem chosen_spec (d:ℕ) : ∃u:ℝ, (u=coeff d ∨ u= -coeff d) ∧
    (coeff d)^2*(∫z:Phase d,‖wigner (GagatsosFourMode.cat d 8) z‖)-1 ≤
      ∫z:Phase d,‖wigner (signedWave d 8 u) z‖ := mass_sign (d:=d) 8 (coeff d) (by norm_num)
def chosen (d:ℕ) := Classical.choose (chosen_spec d)
def raw (d:ℕ) := signedWave d 8 (chosen d)
private theorem sign_spec (d:ℕ) : chosen d=coeff d ∨ chosen d= -coeff d :=
  (Classical.choose_spec (chosen_spec d)).1
private theorem sign_abs (d:ℕ) : |chosen d|=coeff d := by
  rcases sign_spec d with h|h <;> simp [h,(tpos d).le]
private theorem sign_sq (d:ℕ) : chosen d^2=coeff d^2 := by rcases sign_spec d with h|h <;> simp [h]
private theorem cat_weight (d:ℕ) : 0≤energy (GagatsosFourMode.cat d 8) :=
  integral_nonneg (fun _=>sq_nonneg _)
private theorem raw_energy_eq (d:ℕ) : energy (raw d)=1+coeff d^2*energy (GagatsosFourMode.cat d 8) := by
  rw [raw,raw_energy 8 _ (by norm_num),sign_sq]
private theorem energy_low (d:ℕ) : 1≤energy (raw d) := by
  rw [raw_energy_eq]; linarith only [mul_nonneg (sq_nonneg (coeff d)) (cat_weight d)]
private theorem energy_hi (d:ℕ) : energy (raw d)≤1+4*coeff d^2 := by
  rw [raw_energy_eq]; nlinarith only [mul_le_mul_of_nonneg_left (cat_energy (d:=d) 8 (by norm_num)) (sq_nonneg (coeff d))]

def c (d:ℕ) := (Real.sqrt (energy (raw d)))⁻¹
def state (d:ℕ) (x:Position d) := ((c d):ℂ)*raw d x
private theorem cp (d:ℕ) : 0<c d := inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le (energy_low d)))
private theorem c1 (d:ℕ) : c d≤1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (energy_low d))
private theorem c2 (d:ℕ) : c d^2*energy (raw d)=1 := by
  have ep := zero_lt_one.trans_le (energy_low d)
  unfold c; rw [inv_pow,Real.sq_sqrt ep.le,inv_mul_cancel₀ ep.ne']

private theorem coeff_tends : Tendsto coeff atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one apos.le a1
theorem energy_tends : Tendsto (fun d=>energy (raw d)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (show Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds) _ energy_low energy_hi
  simpa using ((coeff_tends.pow 2).const_mul (4:ℝ)).const_add (1:ℝ)
theorem c_tends : Tendsto c atTop (𝓝 1) := by
  change Tendsto (fun d => (Real.sqrt (energy (raw d)))⁻¹) atTop (𝓝 1)
  simpa only [Function.comp_def,Real.sqrt_one,inv_one] using (Real.continuous_sqrt.continuousAt.tendsto.comp energy_tends).inv₀
    (show Real.sqrt 1≠0 by norm_num)

theorem info (d:ℕ) :
    MemLp (state d) 2 ∧ (∫x,‖state d x‖^2)=1 ∧
      Integrable (fun z=>‖wigner (state d) z‖) ∧ Integrable (fun z=>Real.sqrt (Q (state d) z)) := by
  obtain ⟨hm,hw,ho⟩ := wave_info (d:=d) 8 (chosen d) (by norm_num)
  refine ⟨hm.const_mul _,?_,?_,?_⟩
  · simp only [state,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]
    exact c2 d
  · change Integrable (fun z=>‖wigner (fun x => ((c d):ℂ)*raw d x) z‖)
    simp_rw [cross_scale,norm_mul]
    exact hw.norm.const_mul _
  · change Integrable (fun z=>Real.sqrt (Q (fun x => ((c d):ℂ)*raw d x) z))
    simp_rw [Q,Real.sqrt_sq (norm_nonneg _),coherent_scale,norm_mul]
    exact ho.norm.const_mul _

theorem vacuum_limit :
    Tendsto (fun d => ∫x:Position d, ‖state d x-vacuum d x‖^2) atTop (𝓝 0) := by
  have eq (d:ℕ) : (∫x:Position d, ‖state d x-vacuum d x‖^2) = (c d-1)^2+
      c d^2 * (energy (raw d)-1) := by
    change energy (fun x=>(c d:ℂ)*signedWave d 8 (chosen d) x-vacuum d x)=_
    rw [dist_energy 8 _ _ (by norm_num),sign_sq,raw_energy_eq]; ring
  simp_rw [eq]
  simpa using ((c_tends.sub_const 1).pow 2).add ((c_tends.pow 2).mul (energy_tends.sub_const 1))

private def rad : ℝ := Real.sqrt ((8+8⁻¹)/2:ℝ)
private def k : ℝ := Real.sqrt (GagatsosGaussianPackets.width 8)
private theorem small : atten*rad<1 := by
  have hr : rad^2=65/16 := by unfold rad; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have h : (atten*rad)^2<1^2 := by rw [mul_pow,a2,hr]; norm_num
  exact (sq_lt_sq₀ (mul_nonneg apos.le (Real.sqrt_nonneg _)) zero_le_one).mp h
private theorem large : 1<atten^2*k := by
  have hr : k^2=(4097/128:ℝ) := by unfold k; rw [Real.sq_sqrt (GagatsosGaussianPackets.width_pos _ (by norm_num)).le]; norm_num [GagatsosGaussianPackets.width]
  rw [a2]; nlinarith only [hr,show 0≤k from Real.sqrt_nonneg _]

theorem raw_root_limit : Tendsto (fun d => rootArea (raw d)) atTop (𝓝 1) := by
  have diff (d:ℕ) : |rootArea (raw d)-1|≤2*(atten*rad)^d := by
    have h := participation (d:=d) 8 (chosen d) (by norm_num)
    rw [sign_abs,mul_assoc] at h
    simpa only [mul_pow,coeff,rad,raw] using h
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤atten*rad from mul_nonneg apos.le (Real.sqrt_nonneg _)) small
  have l := hp.const_mul (2:ℝ)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _=>abs_nonneg _) diff (by simpa only [mul_zero] using l)

theorem area_limit : Tendsto (fun d => area (state d)) atTop (𝓝 1) := by
  have eq (d:ℕ) : area (state d) = c d ^2 * (rootArea (raw d))^2 := by
    change area (fun x=>(c d:ℂ)*raw d x)=_
    rw [area_scale,area_eq_square]
  simp_rw [eq]
  simpa using (c_tends.pow 2).mul (raw_root_limit.pow 2)

theorem wigner_limit : Tendsto (fun d=>∫z:Phase d, ‖wigner (state d) z‖) atTop atTop := by
  have lo (d:ℕ) : (atten^2*k)^d-3 ≤ ∫z:Phase d, ‖wigner (raw d) z‖ := by
    have h := (Classical.choose_spec (chosen_spec d)).2
    have hW := (GagatsosFourMode.wigner_lower d 8 (by norm_num)).2
    have h₁ := ((sub_le_sub_right (mul_le_mul_of_nonneg_left hW (sq_nonneg (coeff d))) 1)).trans h
    have now : (atten^2*k)^d = coeff d^2*k^d := by rw [mul_pow,←pow_mul,Nat.mul_comm 2 d,pow_mul]; rfl
    have sq1 := pow_le_pow_left₀ (tpos d).le (t_one d) 2
    rw [one_pow] at sq1
    rw [now]
    change _ ≤ ∫z:Phase d, ‖wigner (signedWave d 8 (Classical.choose (chosen_spec d))) z‖
    change coeff d^2*(9/8*k^d-2)-1 ≤ _ at h₁
    have kp : 0≤k := Real.sqrt_nonneg _
    nlinarith only [h₁,sq1,mul_nonneg (sq_nonneg (coeff d)) (pow_nonneg kp d)]
  have l : Tendsto (fun d => ∫z:Phase d, ‖wigner (raw d) z‖) atTop atTop :=
    tendsto_atTop_mono lo (by simpa only [sub_eq_add_neg] using (tendsto_pow_atTop_atTop_of_one_lt large).atTop_add (tendsto_const_nhds (x:=(-3:ℝ))))
  have eq (d:ℕ) : (∫z:Phase d, ‖wigner (state d) z‖) = c d^2*(∫z:Phase d,‖wigner (raw d) z‖) := by
    unfold state
    simp_rw [cross_scale,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,integral_const_mul]
  simp_rw [eq]
  exact (c_tends.pow 2).pos_mul_atTop (by norm_num) l

/-- For every sufficiently large dimension the same normalized family simultaneously
has nearly vacuum Husimi area, lies in the requested L² neighborhood and beats any
specified Wigner-variation threshold. -/
theorem eventually_large_violation (ε M:ℝ) (hε:0<ε) :
    ∀ᶠ d : ℕ in atTop, let f:=state d
      MemLp f 2 ∧ (∫ x,‖f x‖^2)=1 ∧ Integrable (fun z=>‖wigner f z‖) ∧
      Integrable (fun z=>Real.sqrt (Q f z)) ∧
      (∫x:Position d,‖f x-vacuum d x‖^2)<ε^2 ∧ |area f-1|<ε ∧
      M<(∫z:Phase d,‖wigner f z‖) ∧ area f<∫z:Phase d,‖wigner f z‖ := by
  have dv := vacuum_limit.eventually_lt_const (sq_pos_of_pos hε)
  have ar := (Metric.tendsto_nhds.mp area_limit) ε hε
  have ab := area_limit.eventually_lt_const (by norm_num : (1:ℝ)<2)
  filter_upwards [dv,ar,ab,wigner_limit.eventually_gt_atTop (max M 2)] with d v a b w
  obtain ⟨i,j,k,l⟩ := info d
  exact ⟨i,j,k,l,v,by simpa only [Real.dist_eq] using a,
    lt_of_le_of_lt (le_max_left _ _) w,b.trans (lt_of_le_of_lt (le_max_right _ _) w)⟩

end GagatsosGrowingDimension
