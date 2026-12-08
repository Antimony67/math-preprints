import Campaign.GagatsosFixedAreaAmplification
import Campaign.GagatsosCatRootArea
import Campaign.GagatsosSignedSymmetry
import Campaign.GagatsosMeanPhoton

/-! Exact prescribed Husimi area in growing dimension. The scalar
intermediate-value argument is applied to the actual normalized Gaussian
superposition, with its Lebesgue Wigner and coherent-state integrals. -/
noncomputable section
namespace GagatsosExactAreaStates
open MeasureTheory Filter GagatsosProductPhase GagatsosFourMode GagatsosDilution
open scoped Topology

private abbrev m (d : ℕ) := rootArea (cat d 8)
private abbrev r : ℝ := Real.sqrt (65/16)
private abbrev k : ℝ := Real.sqrt (GagatsosGaussianPackets.width 8)
private def v (d:ℕ) := energy (cat d 8)
private def den (d:ℕ) (t:ℝ) := Real.sqrt (1+t^2*v d)
private def c (d:ℕ) (t:ℝ) := (den d t)⁻¹
def state (d:ℕ) (t:ℝ) (x:Position d) := ((c d t:ℝ):ℂ)*signedWave d 8 t x

private theorem v_non (d:ℕ) : 0≤v d := integral_nonneg fun _ => sq_nonneg _
private theorem v_bound (d:ℕ) : v d≤4 := cat_energy (d:=d) _ (by norm_num)
private theorem den_ge (d:ℕ) (t:ℝ) : 1≤den d t :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (v_non d)))
private theorem c_pos (d:ℕ) (t:ℝ) : 0<c d t := inv_pos.mpr (zero_lt_one.trans_le (den_ge d t))
private theorem c_le (d:ℕ) (t:ℝ) : c d t≤1 := inv_le_one_of_one_le₀ (den_ge d t)
private theorem den_le (d:ℕ) {t:ℝ} (ht:0≤t) : den d t≤1+2*t := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [ht,mul_le_mul_of_nonneg_left (v_bound d) (sq_nonneg t)]
private theorem c_sq (d:ℕ) (t:ℝ) : (c d t)^2*(1+t^2*v d)=1 := by
  have hi : 0 < 1+t^2*v d := by have := v_non d; positivity
  rw [c,den,inv_pow,Real.sq_sqrt hi.le,inv_mul_cancel₀ hi.ne']
private theorem info (d:ℕ) (t:ℝ) :
    MemLp (state d t) 2 ∧ energy (state d t)=1 ∧ Integrable (fun z=>‖wigner (state d t) z‖) ∧
      Integrable (fun z=>Real.sqrt (Q (state d t) z)) := by
  obtain ⟨h₂,hw,hq⟩ := wave_info (d:=d) 8 t (by norm_num)
  refine ⟨h₂.const_mul (c d t : ℂ),?_,?_,?_⟩
  · unfold energy state
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]
    change (c d t)^2 * energy (signedWave d 8 t)=1
    rw [raw_energy 8 t (by norm_num)]; exact c_sq d t
  · change Integrable (fun z=>‖wigner (fun x=>(c d t:ℂ)*signedWave d 8 t x) z‖)
    simp_rw [cross_scale,norm_mul]; exact hw.norm.const_mul _
  · change Integrable (fun z=>Real.sqrt (Q (fun x=>(c d t:ℂ)*signedWave d 8 t x) z))
    simp_rw [Q,Real.sqrt_sq (norm_nonneg _),coherent_scale,norm_mul]
    exact hq.norm.const_mul _

private theorem root_eq (d:ℕ) (t:ℝ) :
    rootArea (state d t) = c d t*rootArea (signedWave d 8 t) := by
  unfold rootArea
  change (∫ z, ‖coherent (fun x=>(c d t:ℂ)*signedWave d 8 t x) z‖)/_ = _
  simp_rw [coherent_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (c_pos _ _),integral_const_mul]
  ring
private theorem mass_eq (d:ℕ) (t:ℝ) :
    (∫ z, ‖wigner (state d t) z‖) = (c d t)^2*∫ z, ‖wigner (signedWave d 8 t) z‖ := by
  change (∫ z, ‖wigner (fun x=>(c d t:ℂ)*signedWave d 8 t x) z‖)=_
  simp_rw [cross_scale,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,integral_const_mul]

private theorem small_dist (d:ℕ) {t:ℝ} (ht:0≤t) :
    energy (fun x=>state d t x-vacuum d x) ≤ 8*t^2 := by
  change energy (fun x => (c d t:ℂ)*signedWave d 8 t x-vacuum d x) ≤ _
  rw [dist_energy 8 t _ (by norm_num)]
  have en := v_bound d
  have cl := c_le d t
  have cp := c_pos d t
  have hc : 1-c d t ≤ 2*t := by
    have e : c d t*den d t=1 := inv_mul_cancel₀ (zero_lt_one.trans_le (den_ge d t)).ne'
    have up := mul_le_mul_of_nonneg_left (den_le d ht) cp.le
    have mul := mul_le_mul_of_nonneg_right cl ht
    nlinarith only [e,up,mul]
  have x := pow_le_pow_left₀ (sub_nonneg.mpr cl) hc 2
  have y := pow_le_pow_left₀ cp.le cl 2
  have z := mul_le_mul (mul_le_mul_of_nonneg_right y (sq_nonneg t)) en (v_non d) (by positivity)
  change (c d t-1)^2+(c d t)^2*t^2*v d ≤ _
  nlinarith only [x,z]

private theorem root_cont (d:ℕ) : Continuous (fun t => rootArea (state d t)) := by
  simp_rw [root_eq]
  exact (show Continuous (c d) by unfold c den; fun_prop (disch := intro t; exact (zero_lt_one.trans_le (den_ge d t)).ne')).mul
    (GagatsosSignedSymmetry.rootArea_continuous d 8 (by norm_num))


private def delta (d:ℕ) : ℝ := 2*(m d)⁻¹
private def gain (d:ℕ) : ℝ := (9/32)*(k/(65/16))^d-2
private def tAt (d:ℕ) (u:ℝ) := u/(m d)
private def H (d:ℕ) (u:ℝ) := rootArea (state d (tAt d u))
private def W (d:ℕ) (u:ℝ) := ∫ z, ‖wigner (state d (tAt d u)) z‖

private theorem m_non (d:ℕ) : 0≤m d := by
  unfold m rootArea
  exact div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity)

private theorem r_lower : 2≤r := by
  apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
  norm_num

private theorem m_lower {d:ℕ} (hd : 1≤d) : r^d≤m d := by
  have a : 2≤r^d := r_lower.trans (by simpa using (pow_le_pow_right₀ (by linarith [r_lower] : 1≤r) hd))
  have b : (r^d)⁻¹≤1 := inv_le_one_of_one_le₀ (by linarith)
  linarith only [a,b,(GagatsosCatRootArea.bounds d).1]

private theorem k_grows : 1<k/(65/16:ℝ) := by
  apply (one_lt_div (by norm_num)).mpr
  apply (Real.lt_sqrt (by norm_num)).mpr
  norm_num [GagatsosGaussianPackets.width]

private theorem gain_limit : Tendsto gain atTop atTop := by
  exact ((tendsto_pow_atTop_atTop_of_one_lt k_grows).const_mul_atTop (by norm_num : (0:ℝ)<9/32)).atTop_add
    (tendsto_const_nhds (x:=(-2:ℝ)))

private theorem gain_bound {d:ℕ} (hd : 1≤d) :
    (m d)^2*gain d ≤ ∫ z, ‖wigner (cat d 8) z‖ := by
  have hi := (GagatsosCatRootArea.bounds d).2
  have mpos := m_non d
  have a := pow_le_pow_left₀ mpos hi 2
  have rs : r^2=65/16 := Real.sq_sqrt (by norm_num)
  have simple : (2*r^d)^2=4*(65/16:ℝ)^d := by
    rw [mul_pow,←pow_mul,Nat.mul_comm d 2,pow_mul,rs]; norm_num
  rw [simple] at a
  have q := mul_le_mul_of_nonneg_right a (show 0≤(9/32:ℝ)*(k/(65/16))^d by positivity)
  have one : 1≤(m d)^2 := one_le_pow₀ ((one_le_pow₀ (by linarith [r_lower] : 1≤r)).trans (m_lower hd))
  have cancel : 4*(65/16:ℝ)^d*((9/32)*(k/(65/16))^d)=(9/8)*k^d := by
    rw [show 4*(65/16:ℝ)^d*((9/32)*(k/(65/16))^d)=(9/8)*((65/16)^d*(k/(65/16))^d) by ring,←mul_pow]
    congr 2
    ring
  rw [cancel] at q
  apply le_trans _ (GagatsosFourMode.wigner_lower d 8 (by norm_num)).2
  change (m d)^2*((9/32)*(k/(65/16))^d-2) ≤ (9/8)*k^d-2
  linarith only [q,one]

private theorem level_bounds {a : ℝ} (ha : 1<a) :
    ∀ᶠ d : ℕ in atTop, ∀ u ∈ Set.Icc ((a-1)/2) (a+2),
      (1-delta d*u)*H d u ≤ 1+u ∧ u-1 ≤ (1+delta d*u)*H d u ∧
      u^2*gain d-1-2*u ≤ (1+delta d*u)^2*W d u ∧ (1-delta d*u)^2*(0:ℝ) ≤ u^2*0 := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  intro u hu
  have up : 0≤u := le_trans (by linarith) hu.1
  have mp : 0<m d := (pow_pos (by linarith [r_lower] : 0<r) d).trans_le (m_lower hd)
  let t := tAt d u
  have tp : 0≤t := div_nonneg up mp.le
  have um : t*m d=u := div_mul_cancel₀ u mp.ne'
  have de : delta d * u=2*t := by dsimp [delta,t,tAt]; ring
  have hD := den_le d tp
  have hnorm : den d t*c d t=1 := mul_inv_cancel₀ (zero_lt_one.trans_le (den_ge d t)).ne'
  have hR := GagatsosSignedSymmetry.rootArea_triangle d 8 t (by norm_num) tp
  change t*m d-1 ≤ _ ∧ _ ≤ 1+t*m d at hR
  rw [um] at hR
  have Rn : 0≤H d u := by exact div_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity)
  have WM : 0≤W d u := integral_nonneg fun _ => norm_nonneg _
  have transH : den d t * H d u = rootArea (signedWave d 8 t) := by
    change den d t*rootArea (state d t)=_
    rw [root_eq,←mul_assoc,hnorm,one_mul]
  have transW : (den d t)^2*W d u=∫z,‖wigner (signedWave d 8 t) z‖ := by
    change (den d t)^2*(∫z,‖wigner (state d t) z‖)=_
    rw [mass_eq,←mul_assoc,←mul_pow,hnorm,one_pow,one_mul]
  have lo : 1-2*t≤den d t := by linarith [den_ge d t]
  rw [de]
  refine ⟨(mul_le_mul_of_nonneg_right lo Rn).trans (transH.le.trans hR.2),
    (hR.1.trans transH.ge).trans (mul_le_mul_of_nonneg_right hD Rn),?_,by simp⟩
  have q := mul_le_mul_of_nonneg_left (gain_bound hd) (sq_nonneg t)
  have um2 : t^2*(m d)^2=u^2 := by rw [←mul_pow,um]
  rw [←mul_assoc,um2] at q
  have rW := GagatsosSignedSymmetry.positive_lower d 8 t (by norm_num)
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans (den_ge d t)) hD 2) WM
  linarith only [q,rW,transW,b,up]


/-- At each prescribed finite area strictly above 1, pure normalized states
can have arbitrarily large Wigner variation in all sufficiently large
dimensions. Their distance to the vacuum and their actual mean photon
number can simultaneously be made arbitrarily small. -/
theorem fixed_area (β ε target : ℝ) (hβ : 1<β) (hε : 0<ε) :
    ∀ᶠ d : ℕ in atTop, ∃ f : Position d→ℂ,
      MemLp f 2 ∧ (∫x,‖f x‖^2)=1 ∧ Integrable (fun z=>‖wigner f z‖) ∧
      Integrable (fun z=>Real.sqrt (Q f z)) ∧ area f=β ∧ target < ∫z, ‖wigner f z‖ ∧
      (∫x,‖f x-vacuum d x‖^2)<ε^2 ∧ GagatsosMeanPhoton.meanNumber f < ε := by
  let a := Real.sqrt β
  have ha : 1<a := (Real.lt_sqrt (by norm_num : (0:ℝ)≤1)).mpr (by simpa using hβ)
  have δp (d : ℕ) : 0≤delta d := mul_nonneg (by norm_num) (inv_nonneg.mpr (m_non d))
  have δl : Tendsto delta atTop (𝓝 0) := by
    change Tendsto (fun d : ℕ => 2*(rootArea (cat d 8))⁻¹) atTop (𝓝 0)
    simpa only [mul_zero] using GagatsosCatRootArea.inv_tendsto_zero.const_mul 2
  have hcont (d : ℕ) : Continuous (H d) :=
    (root_cont d).comp (continuous_id.div_const (m d))
  let M := max target 0
  have ev := GagatsosFixedAreaAmplification.fixed_level a ha delta gain (fun _=>0)
    δp (fun _=>le_rfl) δl gain_limit tendsto_const_nhds H W (fun _ _=>0)
    (Eventually.of_forall fun d=>(hcont d).continuousOn) (level_bounds ha) M ε (le_max_right _ _) hε
  have g := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤16/65) (by norm_num : (16/65:ℝ)<1)
  have n := tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ)≤16/65) (by norm_num : (16/65:ℝ)<1)
  let C := GagatsosMeanPhoton.boundConstant
  have cP : 0≤C := GagatsosMeanPhoton.boundConstant_nonneg
  have Dlim := g.const_mul (8*(a+2)^2)
  have Elim := n.const_mul (C*(a+2)^2)
  simp only [mul_zero] at Dlim Elim
  filter_upwards [ev,eventually_ge_atTop (1:ℕ), Dlim.eventually_lt_const (sq_pos_of_pos hε),
    Elim.eventually_lt_const hε] with d hd hd₀ hD hE
  obtain ⟨u,hu,hH,hW,_,_⟩ := hd
  let t := tAt d u
  have mp : 0<m d := (pow_pos (by linarith [r_lower] : 0<r) d).trans_le (m_lower hd₀)
  have up : 0≤u := le_trans (by linarith : 0≤(a-1)/2) hu.1
  have tp : 0≤t := div_nonneg up mp.le
  have tu : t≤ (a+2)/r^d := by
    apply div_le_div₀ (by linarith) hu.2 (by positivity : 0<r^d) (m_lower hd₀)
  have t2 := pow_le_pow_left₀ tp tu 2
  have rs : r^2=65/16 := Real.sq_sqrt (by norm_num)
  have eq : ((a+2)/r^d)^2 = (a+2)^2*(16/65:ℝ)^d := by
    rw [div_pow,←pow_mul,Nat.mul_comm d 2,pow_mul,rs,div_eq_mul_inv,←inv_pow]
    norm_num
  rw [eq] at t2
  obtain ⟨mem,mass,iw,iq⟩ := info d t
  refine ⟨state d t,mem,mass,iw,iq,?_,(le_max_left _ _).trans_lt hW,?_,?_⟩
  · rw [area_eq_square]
    change H d u=a at hH
    change (H d u)^2=β
    rw [hH]
    exact Real.sq_sqrt (by linarith)
  · exact (small_dist d tp).trans_lt (by nlinarith only [t2,hD])
  · have h := GagatsosMeanPhoton.parameter_bound d t (c d t) (by rw [abs_of_pos (c_pos d t)]; exact c_le d t)
    change GagatsosMeanPhoton.meanNumber (state d t) ≤ C*(d:ℝ)*t^2 at h
    have b := mul_le_mul_of_nonneg_left t2 (mul_nonneg cP (Nat.cast_nonneg d))
    exact h.trans_lt (b.trans_lt (by linarith only [hE]))

/-- No finite-valued function of the Husimi area alone is a universal
upper bound when the mode count may vary. -/
theorem no_dimension_free_bound (F : ℝ→ℝ) (β : ℝ) (hβ : 1<β) :
    ∃ (d : ℕ) (f : Position d→ℂ), MemLp f 2 ∧ (∫x,‖f x‖^2)=1 ∧
      Integrable (fun z=>‖wigner f z‖) ∧ Integrable (fun z=>Real.sqrt (Q f z)) ∧
      area f=β ∧ F (area f) < ∫ z, ‖wigner f z‖ := by
  obtain ⟨d,f,h₁,h₂,h₃,h₄,hA,hW,_,_⟩ := (fixed_area β 1 (F β) hβ (by norm_num)).exists
  exact ⟨d,f,h₁,h₂,h₃,h₄,hA,hA ▸ hW⟩

#print axioms fixed_area
#print axioms no_dimension_free_bound
end GagatsosExactAreaStates
