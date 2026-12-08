import Campaign.GagatsosFourMode
import Campaign.GagatsosComplexProfiles
import Campaign.GagatsosPhysicalPacketNorm

/-! Arbitrarily large physical four-mode Wigner variation and a strict Wigner--Husimi
violation in every L² neighborhood of the vacuum. -/
noncomputable section
namespace GagatsosDilution
open MeasureTheory Complex Finset GagatsosProductPhase GagatsosFourMode
open scoped ComplexConjugate
variable {d : ℕ}
local notation "Pos" => Position d
local notation "Ph" => Phase d
def vacuum (d:ℕ) : Position d → ℂ := broad d 1
def signedWave (d:ℕ) (s t : ℝ) (x:Position d) := vacuum d x + ((t:ℂ)*I)*cat d s x

private def prec (s : ℝ) : ℂ := (((s⁻¹)^2:ℝ):ℂ)
private theorem prec_pos {s:ℝ} (h : 0<s) : 0<(prec s).re := sq_pos_of_pos (inv_pos.mpr h)
private theorem width_packet (s : ℝ) (hs:0<s) :
    GagatsosGaussianPackets.packet s=GagatsosComplexPackets.packet (prec s) := by
  have cp : (0:ℝ)<Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hA : GagatsosGaussianPackets.amplitude s = GagatsosComplexPackets.amplitude (prec s) := by
    unfold GagatsosGaussianPackets.amplitude GagatsosComplexPackets.amplitude prec
    simp only [Complex.ofReal_re]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [inv_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr hs.le)]
    field_simp [hs.ne',cp.ne']
  funext x
  simp only [GagatsosGaussianPackets.packet,GagatsosComplexPackets.packet,hA,Complex.ofReal_mul,Complex.ofReal_exp]
  congr 2
  unfold prec
  push_cast
  field_simp [show (s:ℂ)≠0 by exact_mod_cast hs.ne']

private theorem cross_int (s t:ℝ) (hs:0<s) (ht:0<t) :
    Integrable (cross (broad d s) (broad d t)) := by
  have point (z:Ph) : cross (broad d s) (broad d t) z =
    ∏ i, GagatsosGaussianPackets.cross (GagatsosComplexPackets.packet (prec s)) (GagatsosComplexPackets.packet (prec t)) (z i).1 (z i).2 := by
    rw [broad,broad,width_packet s hs,width_packet t ht,cross_product]; rfl
  rw [funext point]
  have h : Integrable (fun z:ℝ × ℝ => ‖GagatsosGaussianPackets.cross
      (GagatsosComplexPackets.packet (prec s)) (GagatsosComplexPackets.packet (prec t)) z.1 z.2‖) :=
    Integrable.of_integral_ne_zero (by rw [GagatsosComplexPackets.physical_cross_mass _ _ (prec_pos hs) (prec_pos ht)]; simp [GagatsosComplexPackets.overlap_ne_zero _ _ (prec_pos hs) (prec_pos ht)])
  have m : Continuous (fun z:ℝ × ℝ => GagatsosGaussianPackets.cross
      (GagatsosComplexPackets.packet (prec s)) (GagatsosComplexPackets.packet (prec t)) z.1 z.2) := by
    simp_rw [GagatsosComplexPackets.physical_cross_eq,GagatsosComplexPackets.cross_value _ _ (prec_pos hs) (prec_pos ht)]
    unfold GagatsosComplexPackets.quad; fun_prop
  exact Integrable.fintype_prod (fun _ => (integrable_norm_iff m.aestronglyMeasurable).mp h)

theorem broad_mass (s:ℝ) (hs:0<s) : (∫x:Pos, ‖broad d s x‖^2)=1 := by
  simp only [broad,productState,norm_prod,←Finset.prod_pow]
  rw [integral_fintype_prod_volume_eq_pow (fun x:ℝ=>‖GagatsosGaussianPackets.packet s x‖^2),
    GagatsosGaussianPackets.packet_mass s hs,one_pow]

private theorem broad_lp (s:ℝ) (hs:0<s) : MemLp (broad d s) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (show Continuous (broad d s) by
    unfold broad productState GagatsosGaussianPackets.packet; fun_prop).aestronglyMeasurable).2
  exact Integrable.of_integral_ne_zero ((broad_mass (d:=d) s hs).trans_ne one_ne_zero)

theorem broad_coherent (s:ℝ) (hs:0<s) :
    (∫ z:Ph,‖coherent (broad d s) z‖)=(2*Real.sqrt (Real.pi*(s+s⁻¹)))^d := by
  simp only [broad,coherent_product,norm_prod,norm_oneCoherent]
  rw [integral_fintype_prod_volume_eq_pow (fun z:ℝ×ℝ=>Real.sqrt (GagatsosVacuumOne.Q
    (GagatsosGaussianPackets.packet s) z.1 z.2)),GagatsosGaussianPackets.husimi_mass s hs,Fintype.card_fin]

theorem broad_wigner (s:ℝ) (hs:0<s) : (∫z:Ph,‖wigner (broad d s) z‖)=1 := by
  simp only [wigner,broad,cross_product,norm_prod]
  change (∫ z:Ph, ∏i, ‖WignerExtremizer.wigner (GagatsosGaussianPackets.packet s) (z i).1 (z i).2‖)=1
  rw [integral_fintype_prod_volume_eq_pow (fun z:ℝ×ℝ=>‖WignerExtremizer.wigner (GagatsosGaussianPackets.packet s) z.1 z.2‖), GagatsosGaussianPackets.wigner_mass s hs,one_pow]

private theorem scaled_cross (f g:Pos→ℂ) (a b:ℂ) (z:Ph) :
    cross (fun x=>a*f x) (fun x=>b*g x) z = (a*conj b)*cross f g z := by
  have e (y:Pos) : lag (fun x=>a*f x) (fun x=>b*g x) z y = (a*conj b)*lag f g z y := by
    unfold lag; simp; ring
  unfold cross; simp_rw [e,integral_const_mul]; ring

private def widths (s:ℝ) : Fin 3→ℝ := ![1,s,s⁻¹]
private def coeff (t:ℝ) : Fin 3→ℂ := ![1,(t:ℂ)*I,(t:ℂ)*I]
private def family (d:ℕ) (s t:ℝ) (i:Fin 3) (x:Position d) := coeff t i*broad d (widths s i) x
private lemma widths_pos (s:ℝ) (hs:0<s) (i:Fin 3): 0<widths s i := by
  fin_cases i <;> simp [widths,hs]

private theorem family_eq (s t : ℝ) : signedWave d s t =
    GagatsosPhysicalPackets.translatedWave (family d s t) (fun _=>0) 0 := by
  funext x
  unfold signedWave GagatsosPhysicalPackets.translatedWave
  simp [family,coeff,widths,Fin.sum_univ_succ,cat,vacuum,mul_add]

theorem wave_info (s t:ℝ) (hs:0<s) :
    MemLp (signedWave d s t) 2 ∧ Integrable (wigner (signedWave d s t)) ∧ Integrable (coherent (signedWave d s t)) := by
  have m (i : Fin 3) : MemLp (family d s t i) 2 := (broad_lp (d:=d) _ (widths_pos s hs i)).const_mul _
  have c (i j:Fin 3) : Integrable (cross (family d s t i) (family d s t j)) := by
    have eq := funext (scaled_cross (broad d (widths s i)) (broad d (widths s j)) (coeff t i) (coeff t j))
    change Integrable (cross (fun x=>_*_) (fun x=>_*_))
    rw [eq]
    exact (cross_int (d:=d) _ _ (widths_pos s hs i) (widths_pos s hs j)).const_mul _
  have o (i:Fin 3) : Integrable (coherent (family d s t i)) := by
    have e (z:Ph) : coherent (family d s t i) z = coeff t i * coherent (broad d (widths s i)) z := by
      have ker (y:Pos) : window (family d s t i) z y=coeff t i * window (broad d (widths s i)) z y := by
        unfold window family; ring
      unfold coherent; simp_rw [ker,integral_const_mul]; ring
    have co : Continuous (broad d (widths s i)) := by unfold broad productState GagatsosGaussianPackets.packet; fun_prop
    have hi := (integrable_norm_iff (coherent_measurable _ co.measurable).aestronglyMeasurable).mp
      (Integrable.of_integral_ne_zero (by rw [broad_coherent (d:=d) _ (widths_pos s hs i)]; have ht:=widths_pos s hs i; positivity) :
        Integrable (fun z:Ph => ‖coherent (broad d (widths s i)) z‖))
    rw [funext e]; exact hi.const_mul _
  rw [family_eq (d:=d)]
  exact ⟨GagatsosPhysicalPackets.wave_memLp _ m _ _,GagatsosPhysicalPackets.wigner_wave_int _ m c _ _,
    GagatsosPhysicalPackets.coherent_wave_int _ m o _ _⟩

private theorem lag_int (f g:Pos→ℂ) (hf:MemLp f 2) (hg:MemLp g 2) (z:Ph) : Integrable (lag f g z) := by
  let q : Pos := fun i=>(z i).1
  have h := (hf.comp_measurePreserving (measurePreserving_add_left volume q)).integrable_mul
    ((hg.comp_measurePreserving (volume.measurePreserving_sub_left q)).star)
  let e (t:Pos) := ∏ i, Complex.exp (((-2*(z i).2*t i:ℝ):ℂ)*I)
  have ce : Continuous e := by unfold e; fun_prop
  apply h.norm.mono' (h.1.mul ce.aestronglyMeasurable)
  filter_upwards with t
  change ‖(_*_:ℂ)*e t‖≤‖(_*_:ℂ)‖
  rw [norm_mul,show ‖e t‖=1 by simp only [e,norm_prod,Complex.norm_exp_ofReal_mul_I,Finset.prod_const_one],mul_one]

private theorem wigner_pair (s t : ℝ) (hs:0<s) (z:Ph) :
    wigner (signedWave d s t) z + wigner (signedWave d s (-t)) z =
      2*wigner (vacuum d) z + (2*(t:ℂ)^2)*wigner (cat d s) z := by
  let a := vacuum d
  let b := cat d s
  have mb : MemLp b 2 := (broad_lp (d:=d) _ hs).add (broad_lp (d:=d) _ (inv_pos.mpr hs))
  have ma : MemLp a 2 := broad_lp (d:=d) 1 (by norm_num)
  have point (y:Pos) : lag (signedWave d s t) (signedWave d s t) z y+lag (signedWave d s (-t)) (signedWave d s (-t)) z y =
      2*lag a a z y+(2*(t:ℂ)^2)*lag b b z y := by
    simp only [lag,signedWave,Complex.star_def,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,
      Complex.ofReal_neg,map_neg,a,b]
    ring_nf
    simp [I_sq]
  have i₁ := (wave_info (d:=d) s t hs).1
  have i₂ := (wave_info (d:=d) s (-t) hs).1
  unfold wigner cross
  rw [←mul_add,←integral_add (lag_int _ _ i₁ i₁ z) (lag_int _ _ i₂ i₂ z)]
  change _ = 2*(_*(∫y,lag a a z y))+(2*(t:ℂ)^2)*(_*(∫y,lag b b z y))
  simp_rw [point,integral_add ((lag_int _ _ ma ma z).const_mul 2) ((lag_int _ _ mb mb z).const_mul _),
    integral_const_mul]
  ring

theorem mass_sign (s t:ℝ) (hs:0<s) :
    ∃u:ℝ, (u=t ∨ u= -t) ∧
    t^2*(∫z:Ph, ‖wigner (cat d s) z‖)-1 ≤ ∫z:Ph, ‖wigner (signedWave d s u) z‖ := by
  let W (u:ℝ) (z:Ph) := wigner (signedWave d s u) z
  let Z (z:Ph) := wigner (vacuum d) z
  let C (z:Ph) := wigner (cat d s) z
  have iz : Integrable (fun z:Ph => ‖Z z‖) := (cross_int (d:=d) 1 1 (by norm_num) (by norm_num)).norm
  have pc (z:Ph) : (2*t^2)*‖C z‖ ≤ ‖W t z‖+‖W (-t) z‖+2*‖Z z‖ := by
    have eq : ((2*t^2:ℝ):ℂ)*C z = W t z+W (-t) z-2*Z z := by
      dsimp only [C,W,Z]; push_cast
      linear_combination -wigner_pair (d:=d) s t hs z
    have h := (norm_sub_le (W t z + W (-t) z) (2*Z z)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    rw [←eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_mul] at h
    simpa using h
  have iw (u:ℝ) : Integrable (fun z:Ph=>‖W u z‖) := (wave_info (d:=d) s u hs).2.1.norm
  have bd := integral_mono ((wigner_lower d s hs).1.const_mul (2*t^2)) (((iw t).add (iw (-t))).add (iz.const_mul 2)) pc
  rw [integral_const_mul,integral_add' ((iw t).add (iw (-t))) (iz.const_mul 2),
    integral_add' (iw t) (iw (-t)),integral_const_mul] at bd
  change _ ≤ _+_+2*(∫z:Ph, ‖wigner (broad d 1) z‖) at bd
  rw [broad_wigner (d:=d) 1 (by norm_num)] at bd
  by_cases hp : (∫z:Ph, ‖W (-t) z‖) ≤ ∫z:Ph, ‖W t z‖
  · exact ⟨t,Or.inl rfl,by change _ ≤ ∫z:Ph, ‖W t z‖; linarith only [bd,hp]⟩
  · exact ⟨-t,Or.inr rfl,by change _ ≤ ∫z:Ph, ‖W (-t) z‖; linarith only [bd,le_of_not_ge hp]⟩

theorem coh_point (s t:ℝ) (hs:0<s) (z:Ph) :
    coherent (signedWave d s t) z = coherent (vacuum d) z +
      (t:ℂ)*I*(coherent (broad d s) z + coherent (broad d s⁻¹) z) := by
  have hi (u:ℝ) (hu:0<u) : Integrable (window (broad d u) z) :=
    window_product_int d _ z (fun i => GagatsosGaussianPackets.overlap_kernel_integrable u hu _ _)
  have e (y:Pos) : window (signedWave d s t) z y=window (broad d 1) z y+
     (t:ℂ)*I*(window (broad d s) z y+window (broad d s⁻¹) z y) := by
    unfold window signedWave cat vacuum; simp only [Pi.add_apply]; ring
  have ii : Integrable (fun y:Pos => (t:ℂ)*I*(window (broad d s) z y+window (broad d s⁻¹) z y)) :=
    ((hi s hs).add (hi _ (inv_pos.mpr hs))).const_mul _
  unfold coherent
  rw [funext e,integral_add (hi 1 (by norm_num)) ii,
    integral_const_mul,integral_add (hi s hs) (hi _ (inv_pos.mpr hs))]
  unfold vacuum
  ring

def energy (f:Pos→ℂ) := ∫x:Pos,‖f x‖^2

theorem cat_lp (s:ℝ) (hs:0<s) : MemLp (cat d s) 2 :=
  (broad_lp (d:=d) _ hs).add (broad_lp (d:=d) _ (inv_pos.mpr hs))

theorem cat_energy (s:ℝ) (hs:0<s) : energy (cat d s) ≤ 4 := by
  have h (v:ℝ) (hv:0<v): Integrable (fun x:Pos => ‖broad d v x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (broad_lp (d:=d) v hv).aestronglyMeasurable).1 (broad_lp (d:=d) v hv)
  have h₀ := (memLp_two_iff_integrable_sq_norm (cat_lp (d:=d) s hs).aestronglyMeasurable).1 (cat_lp (d:=d) s hs)
  have p (x:Pos) : ‖cat d s x‖^2 ≤ 2*(‖broad d s x‖^2 + ‖broad d s⁻¹ x‖^2) := by
    have ab := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (broad d s x) (broad d s⁻¹ x)) 2
    change ‖broad d s x+broad d s⁻¹ x‖^2≤_
    nlinarith only [ab,sq_nonneg (‖broad d s x‖-‖broad d s⁻¹ x‖)]
  have m := integral_mono h₀ (((h s hs).add (h _ (inv_pos.mpr hs))).const_mul 2) p
  rw [integral_const_mul,integral_add' (h s hs) (h _ (inv_pos.mpr hs)),broad_mass (d:=d) s hs,broad_mass (d:=d) _ (inv_pos.mpr hs)] at m
  exact m.trans_eq (by norm_num)

private theorem broad_im (s:ℝ) (x:Pos) : (broad d s x).im=0 := by
  unfold broad productState GagatsosGaussianPackets.packet
  rw [←Complex.ofReal_prod,Complex.ofReal_im]

theorem dist_energy (s t c:ℝ) (hs:0<s) :
    energy (fun x=> (c:ℂ)*signedWave d s t x-vacuum d x) =
      (c-1)^2+c^2*t^2*energy (cat d s) := by
  have hv (x:Pos) : (vacuum d x).im=0 := broad_im (d:=d) 1 x
  have hb (x:Pos) : (cat d s x).im=0 := by change (broad d s x+broad d s⁻¹ x).im=0; simp [broad_im (d:=d)]
  have p (x:Pos) : ‖(c:ℂ)*signedWave d s t x-vacuum d x‖^2 =
      (c-1)^2*‖vacuum d x‖^2+(c^2*t^2)*‖cat d s x‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,signedWave,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,hv,hb]
    ring
  have m := broad_lp (d:=d) 1 (by norm_num)
  have l := cat_lp (d:=d) s hs
  unfold energy
  simp_rw [p]
  unfold vacuum
  rw [integral_add (((memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).1 m).const_mul _)
      (((memLp_two_iff_integrable_sq_norm l.aestronglyMeasurable).1 l).const_mul _),
    integral_const_mul,integral_const_mul]
  change _*(∫x:Pos,‖broad d 1 x‖^2)+_ = _
  rw [broad_mass (d:=d) 1 (by norm_num),mul_one]

theorem raw_energy (s t:ℝ) (hs:0<s) :
    energy (signedWave d s t)=1+t^2*energy (cat d s) := by
  have hv (x:Pos) : (vacuum d x).im=0 := broad_im (d:=d) 1 x
  have hb (x:Pos) : (cat d s x).im=0 := by change (broad d s x+broad d s⁻¹ x).im=0; simp [broad_im (d:=d)]
  have p (x:Pos) : ‖signedWave d s t x‖^2 = ‖vacuum d x‖^2+t^2*‖cat d s x‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,signedWave,Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,hv,hb]
    ring
  have m := broad_lp (d:=d) 1 (by norm_num)
  have l := cat_lp (d:=d) s hs
  unfold energy; simp_rw [p]
  unfold vacuum
  rw [integral_add ((memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).1 m)
    (((memLp_two_iff_integrable_sq_norm l.aestronglyMeasurable).1 l).const_mul _),integral_const_mul]
  change (∫x:Pos,‖broad d 1 x‖^2)+_ = _
  rw [broad_mass (d:=d) 1 (by norm_num)]


def rootArea (f:Pos→ℂ) := (∫ z:Ph,‖coherent f z‖)/(Real.sqrt (8*Real.pi))^d

theorem area_eq_square (f:Pos→ℂ) : area f=rootArea f^2 := by
  unfold area Q rootArea
  simp only [Real.sqrt_sq (norm_nonneg _),div_pow]
  rw [←pow_mul,Nat.mul_comm d 2,pow_mul,Real.sq_sqrt (by positivity)]

theorem participation (s t:ℝ) (hs:0<s) :
    |rootArea (signedWave d s t)-1| ≤ 2*|t| *(Real.sqrt ((s+s⁻¹)/2))^d := by
  let O (u:ℝ) (z:Ph) := coherent (broad d u) z
  let V (z:Ph) := coherent (signedWave d s t) z
  have hi (u:ℝ) (hu:0<u) : Integrable (fun z:Ph=> ‖O u z‖) :=
    Integrable.of_integral_ne_zero (by change (∫z:Ph, ‖coherent (broad d u) z‖) ≠ 0; rw [broad_coherent (d:=d) _ hu]; positivity)
  have H (z:Ph) : ‖‖V z‖-‖O 1 z‖‖ ≤ |t| *(‖O s z‖+‖O s⁻¹ z‖) := by
    have h := abs_norm_sub_norm_le (V z) (O 1 z)
    have e : V z-O 1 z=(t:ℂ)*I*(O s z+O s⁻¹ z) := by
      dsimp only [V,O]; rw [coh_point (d:=d) s t hs]; unfold vacuum; ring
    rw [e,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _))
  have m := norm_integral_le_of_norm_le (((hi s hs).add (hi _ (inv_pos.mpr hs))).const_mul |t|) (ae_of_all _ H)
  have vi : Integrable (fun z:Ph => ‖V z‖) := (wave_info (d:=d) s t hs).2.2.norm
  rw [integral_sub vi (hi 1 (by norm_num)),integral_const_mul,integral_add' (hi s hs) (hi _ (inv_pos.mpr hs))] at m
  have mass (u:ℝ) (hu:0<u) : (∫z:Ph,‖O u z‖) = (Real.sqrt (8*Real.pi))^d *
    (Real.sqrt ((u+u⁻¹)/2))^d := by
    rw [←mul_pow]; dsimp only [O]
    rw [broad_coherent (d:=d) u hu]
    congr 1
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    ring
  rw [mass 1 (by norm_num),mass s hs,mass s⁻¹ (inv_pos.mpr hs),inv_inv,add_comm s⁻¹ s,Real.norm_eq_abs] at m
  norm_num only [inv_one,one_add_one_eq_two,div_self (by norm_num : (2:ℝ)≠0),Real.sqrt_one,one_pow,mul_one] at m
  have hpos : 0<(Real.sqrt (8*Real.pi))^d := by positivity
  unfold rootArea
  rw [show (∫z:Ph,‖coherent (signedWave d s t) z‖)/(Real.sqrt (8*Real.pi))^d-1 =
    ((∫z:Ph,‖V z‖)-(Real.sqrt (8*Real.pi))^d)/(Real.sqrt (8*Real.pi))^d by
    rw [sub_div,div_self hpos.ne'],abs_div,abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  exact m.trans_eq (by ring)

end GagatsosDilution
