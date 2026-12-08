import Campaign.GagatsosDilution

/-! Arbitrarily large physical four-mode Wigner variation and a strict Wigner--Husimi
violation in every L² neighborhood of the vacuum. -/
noncomputable section
namespace GagatsosDiluteFour
open MeasureTheory Complex Finset GagatsosProductPhase GagatsosFourMode
abbrev Pos := Position 4
abbrev Ph := Phase 4
def vacuum : Pos → ℂ := GagatsosDilution.vacuum 4
def signedWave (s t : ℝ) : Pos → ℂ := GagatsosDilution.signedWave 4 s t

private theorem area_signed (s t : ℝ) (hs : 0<s) :
    area (signedWave s t) ≤ (1+2*|t| *((s+s⁻¹)/2)^2)^2 := by
  have b := (abs_le.mp (GagatsosDilution.participation (d:=4) s t hs)).2
  rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)] at b
  rw [GagatsosDilution.area_eq_square]
  apply pow_le_pow_left₀ (by unfold GagatsosDilution.rootArea; positivity)
  exact (sub_le_iff_le_add.mp b).trans_eq (add_comm _ _)

private theorem scalar_gap (t M : ℝ) (ht:0<t) (h1:t≤1) (hM:0≤M) :
    ∃s:ℝ, 0<s ∧ (1+2*t*((s+s⁻¹)/2)^2)^2 <
        t^2*((9/8:ℝ)*(Real.sqrt (GagatsosGaussianPackets.width s))^4-2)-1 ∧
      5*M < t^2*((9/8:ℝ)*(Real.sqrt (GagatsosGaussianPackets.width s))^4-2)-1 := by
  let s := (1000*(M+1)+20)/t
  have sp : 0<s := by dsimp [s]; positivity
  have big : 1000*(M+1)+20=t*s := by dsimp [s]; field_simp
  have ge : 20 ≤ s := by nlinarith only [big,mul_le_mul_of_nonneg_right h1 sp.le,hM]
  have inv : s⁻¹ ≤ s/100 := by rw [inv_eq_one_div,div_le_div_iff₀ sp (by norm_num)]; nlinarith only [ge,sq_nonneg (s-20)]
  have rad : 2*((s+s⁻¹)/2)^2 ≤ 13/25*s^2 := by
    have sq := pow_le_pow_left₀ (by positivity : 0≤s+s⁻¹) (add_le_add_right inv s) 2
    nlinarith only [sq,sq_nonneg s]
  have w : s^2/2 ≤ GagatsosGaussianPackets.width s := by
    unfold GagatsosGaussianPackets.width; nlinarith only [sq_nonneg s⁻¹]
  have wq := pow_le_pow_left₀ (by positivity : 0≤s^2/2) w 2
  have we : (Real.sqrt (GagatsosGaussianPackets.width s))^4 = (GagatsosGaussianPackets.width s)^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (GagatsosGaussianPackets.width_pos s sp).le]
  let v := t*s^2
  have bv : 1000*(M+1)+20 ≤ v := by
    dsimp [v]; rw [big]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [ge,sq_nonneg (s-1)]) ht.le
  have vp : 1000 ≤ v := by linarith
  have vp' : 0≤v := by linarith
  have tsq : t^2≤1 := by nlinarith only [mul_le_mul_of_nonneg_left h1 ht.le,h1]
  have lo : (9/32:ℝ)*v^2-3 ≤ t^2*(9/8*(Real.sqrt (GagatsosGaussianPackets.width s))^4-2)-1 := by
    dsimp [v]; rw [we]
    nlinarith only [mul_le_mul_of_nonneg_left wq (sq_nonneg t),tsq]
  have aa : 1+2*t*((s+s⁻¹)/2)^2 ≤ 1+13/25*v := by
    dsimp [v]; nlinarith only [mul_le_mul_of_nonneg_left rad ht.le]
  refine ⟨s,sp,(pow_le_pow_left₀ (by positivity) aa 2).trans_lt (?_ : (1+13/25*v)^2 < _),?_⟩
  · apply lt_of_lt_of_le _ lo
    nlinarith only [mul_nonneg (sub_nonneg.mpr vp) vp',vp]
  · apply lt_of_lt_of_le _ lo
    nlinarith only [mul_nonneg (sub_nonneg.mpr vp) vp',bv,hM]

/-- In each physical four-mode L² ball about the standard vacuum, normalized
pure states violate the sharp conjecture with arbitrarily large Wigner L¹ norm. -/
theorem near_vacuum_unbounded (ε M:ℝ) (hε:0<ε) :
    ∃g:Pos→ℂ, MemLp g 2 ∧ (∫x,‖g x‖^2)=1 ∧ (∫x,‖g x-vacuum x‖^2)<ε^2 ∧
      Integrable (fun z:Ph=>‖wigner g z‖) ∧ Integrable (fun z:Ph=>Real.sqrt (Q g z)) ∧
      M < ∫z:Ph,‖wigner g z‖ ∧ area g < ∫z:Ph,‖wigner g z‖ := by
  let t := min (ε/8) (1/4:ℝ)
  have ht : 0<t := lt_min (by positivity) (by norm_num)
  have heps : t ≤ ε/8 := min_le_left _ _
  have ht' : t≤1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨s,hs,sg,big⟩ := scalar_gap t (max M 0) ht ht' (le_max_right _ _)
  obtain ⟨u,hu,ub⟩ := GagatsosDilution.mass_sign (d:=4) s t hs
  have hu₁ : |u|=t := by rcases hu with e|e <;> simp [e,ht.le]
  have hu₂ : u^2=t^2 := by rcases hu with e|e <;> simp [e]
  let f := signedWave s u
  let e := GagatsosDilution.energy f
  let a := t^2*GagatsosDilution.energy (cat 4 s)
  let c := (Real.sqrt e)⁻¹
  have a0 : 0≤a := mul_nonneg (sq_nonneg t) (integral_nonneg (fun _ => sq_nonneg _))
  have a₄ : a≤4*t^2 := (mul_le_mul_of_nonneg_left (GagatsosDilution.cat_energy (d:=4) s hs) (sq_nonneg t)).trans_eq (mul_comm _ _)
  have ee : e=1+a := (GagatsosDilution.raw_energy (d:=4) s u hs).trans (by rw [hu₂])
  have hE : 0<e := by linarith only [ee,a0]
  have e1 : 1≤e := by linarith only [ee,a0]
  have e5 : e≤5 := by
    have hts := pow_le_pow_left₀ ht.le ht' 2
    rw [one_pow] at hts
    linarith only [ee,a₄,hts]
  have hc : 0<c := inv_pos.mpr (Real.sqrt_pos.mpr hE)
  have hc2 : c^2*e=1 := by
    dsimp [c]; rw [inv_pow,Real.sq_sqrt hE.le,inv_mul_cancel₀ hE.ne']
  have hc1 : c≤1 := by
    dsimp [c]; exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr e1)
  have c2 : c^2≤1 := by simpa using pow_le_pow_left₀ hc.le hc1 2
  have hW := (wigner_lower 4 s hs).2
  have lower := (sub_le_sub_right (mul_le_mul_of_nonneg_left hW (sq_nonneg t)) 1).trans ub
  have gap : area f < ∫z:Ph,‖wigner f z‖ := by
    have b := area_signed s u hs
    rw [hu₁] at b
    exact (b.trans_lt sg).trans_le lower
  have hi := GagatsosDilution.wave_info (d:=4) s u hs
  obtain ⟨gm,gu,gw,gq,gap'⟩ := GagatsosPhysicalPackets.normalize_violation f hi.1 hi.2.1 hi.2.2 gap
  refine ⟨GagatsosPhysicalPackets.normalized f,gm,gu,?_,gw,gq,?_,gap'⟩
  · change GagatsosDilution.energy (fun x=> (c:ℂ)*signedWave s u x-vacuum x)<ε^2
    unfold signedWave vacuum
    rw [GagatsosDilution.dist_energy (d:=4) s u c hs,hu₂, mul_assoc]
    change (c-1)^2+c^2*a < ε^2
    have ca : c^2*a = 1-c^2 := by rw [ee] at hc2; linarith only [hc2]
    have k : (c-1)^2 ≤ c^2*a := by rw [ca]; nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hc1)]
    have kd := mul_le_mul_of_nonneg_right c2 a0
    have low : (c-1)^2+c^2*a≤8*t^2 := by linarith only [k,kd,a₄]
    apply lt_of_le_of_lt low
    nlinarith only [pow_le_pow_left₀ ht.le heps 2,sq_pos_of_pos hε]
  · change M < ∫z:Ph,‖wigner (fun x=>(c:ℂ)*f x) z‖
    simp_rw [cross_scale,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,integral_const_mul]
    have me : e*max M 0 < ∫z:Ph,‖wigner f z‖ :=
      ((mul_le_mul_of_nonneg_right e5 (le_max_right M 0)).trans_lt big).trans_le lower
    calc
      M ≤ max M 0 := le_max_left _ _
      _ = c^2*(e*max M 0) := by rw [←mul_assoc,hc2,one_mul]
      _ < _ := mul_lt_mul_of_pos_left me (sq_pos_of_pos hc)

end GagatsosDiluteFour
