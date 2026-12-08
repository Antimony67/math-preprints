import Campaign.GagatsosGaussianPackets
import Campaign.GagatsosGaussianOscillation
import Campaign.GagatsosProductPhase

/-! Explicit counterexample to the proposed multimode Wigner--Husimi
inequality. The wavefunction is a sum of two positive, centered products
of normalized Gaussian packets with reciprocal widths. -/
noncomputable section
namespace GagatsosFourMode
open MeasureTheory Complex GagatsosGaussianPackets GagatsosProductPhase
open scoped ComplexConjugate
abbrev broad (d : ℕ) (s : ℝ) := productState d (packet s)
def cat (d : ℕ) (s : ℝ) : Position d → ℂ := broad d s + broad d s⁻¹

private def diag (d : ℕ) (s : ℝ) (z : Phase d) :=
  ∏ i, WignerExtremizer.wigner (packet s) (z i).1 (z i).2
private def interference (d : ℕ) (s : ℝ) (z : Phase d) :=
  ∏ i, GagatsosGaussianPackets.cross (packet s) (packet s⁻¹) (z i).1 (z i).2
private def env (d : ℕ) (s : ℝ) (z : Phase d) := ∏ i, envelope s (z i).1 (z i).2

private theorem diag_mass (d : ℕ) (s : ℝ) (hs : 0<s) :
    (∫ z : Phase d, ‖diag d s z‖) = 1 := by
  unfold diag
  simp only [norm_prod]
  rw [integral_fintype_prod_volume_eq_pow (fun r : ℝ×ℝ => ‖WignerExtremizer.wigner (packet s) r.1 r.2‖),
    wigner_mass s hs,one_pow]

private theorem env_mass (d : ℕ) (s : ℝ) (hs : 0<s) :
    (∫ z, env d s z)=(Real.sqrt (width s))^d := by
  unfold env
  rw [integral_fintype_prod_volume_eq_pow (fun z : ℝ×ℝ => envelope s z.1 z.2),envelope_mass s hs,Fintype.card_fin]

private theorem env_nonneg (d : ℕ) (s : ℝ) (z : Phase d) : 0 ≤ env d s z := by
  apply Finset.prod_nonneg
  intro i _
  unfold envelope
  positivity

private theorem env_form (d : ℕ) (s : ℝ) (z : Phase d) : env d s z =
    (1/(Real.pi*Real.sqrt (width s)))^d*GagatsosGaussianOscillation.weights d (1/width s) z := by
  unfold env envelope GagatsosGaussianOscillation.weights GagatsosGaussianOscillation.weight
  simp_rw [show ∀ a : ℝ, -a / width s = -(1/width s)*a by intro; ring,div_eq_inv_mul]
  simp [Finset.prod_mul_distrib]

private theorem interference_form (d : ℕ) (s : ℝ) (hs : 0<s) (z : Phase d) :
    interference d s z = (env d s z:ℂ) *
      exp (((GagatsosGaussianOscillation.angles d (chirp s) z:ℝ):ℂ)*I) := by
  unfold interference env GagatsosGaussianOscillation.angles GagatsosGaussianOscillation.phase
  simp_rw [cross_reciprocal s hs]
  rw [Finset.prod_mul_distrib,← Complex.ofReal_prod,←Complex.exp_sum,←Finset.sum_mul,←Complex.ofReal_sum]

private theorem interference_mass (d : ℕ) (s : ℝ) (hs : 0<s) :
    (9/16:ℝ)*(Real.sqrt (width s))^d ≤ ∫ z, |(interference d s z).re| := by
  have point (z) : |(interference d s z).re|=env d s z *
      |Real.cos (GagatsosGaussianOscillation.angles d (chirp s) z)| := by
    rw [interference_form d s hs,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re,abs_mul,abs_of_nonneg (env_nonneg _ _ _)]
  rw [← env_mass d s hs]
  simp_rw [point,env_form,mul_assoc,integral_const_mul]
  have h := GagatsosGaussianOscillation.absolute_cos d (1/width s) (chirp s)
    (one_div_pos.mpr (width_pos s hs))
  have c : 0≤(1/(Real.pi*Real.sqrt (width s)))^d := by positivity
  exact (le_of_eq (mul_left_comm _ _ _)).trans (mul_le_mul_of_nonneg_left h c)

private theorem cat_wigner (d : ℕ) (s : ℝ) (hs : 0<s) (z : Phase d) :
    wigner (cat d s) z = diag d s z+interference d s z+conj (interference d s z)+diag d s⁻¹ z := by
  have hi (u v : ℝ) (hu : 0<u) (hv : 0<v) :
      Integrable (lag (broad d u) (broad d v) z) :=
    lag_product_int d _ _ z (fun i => cross_kernel_integrable u v hu hv _ _)
  have ht := inv_pos.mpr hs
  rw [cat,wigner_add _ _ _ (hi _ _ hs hs) (hi _ _ hs ht) (hi _ _ ht hs) (hi _ _ ht ht)]
  simp only [broad,cross_product,diag,interference,map_prod]
  have rev (i : Fin d) : oneCross (packet s⁻¹) (packet s) (z i) =
      conj (GagatsosGaussianPackets.cross (packet s) (packet s⁻¹) (z i).1 (z i).2) := cross_swap _ _ _ _
  simp_rw [rev]
  rfl

theorem wigner_lower (d : ℕ) (s : ℝ) (hs : 0<s) :
    Integrable (fun z => ‖wigner (cat d s) z‖) ∧
    (9/8:ℝ)*(Real.sqrt (width s))^d-2 ≤ ∫ z, ‖wigner (cat d s) z‖ := by
  have dm (t : ℝ) (ht : 0<t) : Integrable (fun z => ‖diag d t z‖) :=
    Integrable.of_integral_ne_zero (by rw [diag_mass _ _ ht]; norm_num)
  have em : Integrable (env d s) := Integrable.of_integral_ne_zero (by
    rw [env_mass d s hs]; exact pow_ne_zero _ (Real.sqrt_pos.mpr (width_pos s hs)).ne')
  have eq (z) : ‖interference d s z‖=env d s z := by
    rw [interference_form d s hs,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (env_nonneg _ _ _)]
  have cm : Continuous (cat d s) := by unfold cat broad productState packet; fun_prop
  have iw : Integrable (fun z => ‖wigner (cat d s) z‖) := by
    apply ((((dm s hs).add em).add em).add (dm _ (inv_pos.mpr hs))).mono'
      (wigner_measurable _ cm.measurable).norm.aestronglyMeasurable
    filter_upwards with z
    change ‖‖wigner (cat d s) z‖‖ ≤ ((‖diag d s z‖ + env d s z) + env d s z)+‖diag d s⁻¹ z‖
    rw [Real.norm_of_nonneg (norm_nonneg _),cat_wigner d s hs]
    have u := norm_add_le (diag d s z) (interference d s z)
    have v := norm_add_le (diag d s z+interference d s z) (conj (interference d s z))
    have w := norm_add_le (diag d s z+interference d s z+conj (interference d s z)) (diag d s⁻¹ z)
    rw [Complex.norm_conj,eq] at v
    rw [eq] at u
    linarith
  have ci : Integrable (fun z => |(interference d s z).re|) := by
    apply em.mono' (show Continuous (fun z => |(interference d s z).re|) by
      simp_rw [interference_form d s hs]; unfold env envelope GagatsosGaussianOscillation.angles
        GagatsosGaussianOscillation.phase; fun_prop).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (abs_nonneg _),←eq]
    exact Complex.abs_re_le_norm _
  have dest (z) : 2*|(interference d s z).re| ≤ ‖wigner (cat d s) z‖+‖diag d s z‖+‖diag d s⁻¹ z‖ := by
    have e : ((2*(interference d s z).re:ℝ):ℂ) = wigner (cat d s) z-diag d s z-diag d s⁻¹ z := by
      rw [cat_wigner d s hs]
      rw [←Complex.add_conj]
      ring
    calc
      _ = ‖((2*(interference d s z).re:ℝ):ℂ)‖ := by simp [Complex.norm_real]
      _ ≤ _ := by rw [e]; exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  have q := integral_mono (ci.const_mul 2) ((iw.add (dm s hs)).add (dm _ (inv_pos.mpr hs))) dest
  rw [integral_const_mul,integral_add' (iw.add (dm _ hs)) (dm _ (inv_pos.mpr hs)),
    integral_add' iw (dm _ hs),diag_mass d s hs,diag_mass d _ (inv_pos.mpr hs)] at q
  exact ⟨iw,by linarith [interference_mass d s hs]⟩

private theorem coherent_l1 (d : ℕ) (s : ℝ) (hs : 0<s) :
    (∫ z, ‖coherent (broad d s) z‖) = (2*Real.sqrt (Real.pi*(s+s⁻¹)))^d := by
  simp only [broad,coherent_product,norm_prod,norm_oneCoherent]
  rw [integral_fintype_prod_volume_eq_pow
    (fun z : ℝ×ℝ => Real.sqrt (GagatsosVacuumOne.Q (packet s) z.1 z.2)),husimi_mass s hs,Fintype.card_fin]

theorem area_upper (d : ℕ) (s : ℝ) (hs : 0<s) :
    Integrable (fun z => Real.sqrt (Q (cat d s) z)) ∧ area (cat d s) ≤ 4*((s+s⁻¹)/2)^d := by
  have hi (t : ℝ) (ht : 0<t) : Integrable (fun z => ‖coherent (broad d t) z‖) :=
    Integrable.of_integral_ne_zero (by rw [coherent_l1 d t ht]; positivity)
  have sum_eq (z : Phase d) : coherent (cat d s) z = coherent (broad d s) z+coherent (broad d s⁻¹) z :=
    coherent_add _ _ _ (window_product_int d _ z (fun i => overlap_kernel_integrable s hs _ _))
      (window_product_int d _ z (fun i => overlap_kernel_integrable _ (inv_pos.mpr hs) _ _))
  have cm : Continuous (cat d s) := by unfold cat broad productState packet; fun_prop
  have dom (z : Phase d) : ‖coherent (cat d s) z‖ ≤ ‖coherent (broad d s) z‖ + ‖coherent (broad d s⁻¹) z‖ := by
    rw [sum_eq]; exact norm_add_le _ _
  have int : Integrable (fun z => ‖coherent (cat d s) z‖) := by
    apply ((hi s hs).add (hi _ (inv_pos.mpr hs))).mono' (coherent_measurable _ cm.measurable).norm.aestronglyMeasurable
    exact ae_of_all _ (fun z => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact dom z)
  have bound := integral_mono int ((hi s hs).add (hi _ (inv_pos.mpr hs))) dom
  rw [integral_add' (hi s hs) (hi _ (inv_pos.mpr hs)),coherent_l1 d s hs,coherent_l1 d _ (inv_pos.mpr hs),
    inv_inv,add_comm s⁻¹ s,←two_mul] at bound
  simp only [Q,Real.sqrt_sq (norm_nonneg _),area]
  refine ⟨int,?_⟩
  apply (div_le_iff₀ (show 0<(8*Real.pi)^d by positivity)).mpr
  apply (pow_le_pow_left₀ (integral_nonneg (fun _ => norm_nonneg _)) bound 2).trans_eq
  rw [mul_pow,←pow_mul, Nat.mul_comm d 2,pow_mul,mul_pow,
    Real.sq_sqrt (by positivity : 0≤Real.pi*(s+s⁻¹))]
  rw [mul_assoc,←mul_pow]
  congr 2 <;> ring

private theorem cat_mem (d : ℕ) (s : ℝ) (hs : 0<s) : MemLp (cat d s) 2 := by
  have prod_mem (t : ℝ) (ht : 0<t) : MemLp (broad d t) 2 := by
    apply (memLp_two_iff_integrable_sq_norm (show Continuous (broad d t) by unfold broad productState packet; fun_prop).aestronglyMeasurable).mpr
    have h := (memLp_two_iff_integrable_sq_norm (packet_memLp t ht).aestronglyMeasurable).mp (packet_memLp t ht)
    simp only [broad,productState,norm_prod,←Finset.prod_pow]
    exact Integrable.fintype_prod (fun _ => h)
  exact (prod_mem s hs).add (prod_mem _ (inv_pos.mpr hs))

private theorem cat_energy_pos (d : ℕ) (s : ℝ) (hs : 0<s) :
    0 < ∫ x, ‖cat d s x‖^2 := by
  have h := cat_mem d s hs
  apply integral_pos_of_integrable_nonneg_nonzero (x:=(0:Position d))
    (by unfold cat broad productState packet; fun_prop)
    ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h) (fun _ => sq_nonneg _)
  have pos (t : ℝ) (ht : 0<t) : 0<amplitude t := by unfold amplitude; positivity
  have hz (t : ℝ) : broad d t (0:Position d) = (amplitude t:ℂ)^d := by
    simp [broad,productState,packet]
  change ‖broad d s 0 + broad d s⁻¹ 0‖^2 ≠ 0
  rw [hz,hz,← Complex.ofReal_pow,←Complex.ofReal_pow,← Complex.ofReal_add]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr
    (add_pos (pow_pos (pos s hs) _) (pow_pos (pos _ (inv_pos.mpr hs)) _)).ne'))

/-- The L²-normalized positive real Schwartz superposition used below. -/
def normalized (d : ℕ) (s : ℝ) (x : Position d) : ℂ :=
  ((Real.sqrt (∫ t, ‖cat d s t‖^2))⁻¹:ℝ) * cat d s x

theorem normalized_info (d : ℕ) (s : ℝ) (hs : 0<s) :
    MemLp (normalized d s) 2 ∧ (∫ x, ‖normalized d s x‖^2)=1 := by
  let e := ∫ x, ‖cat d s x‖^2
  have he : 0<e := cat_energy_pos d s hs
  refine ⟨(cat_mem d s hs).const_mul (((Real.sqrt e)⁻¹:ℝ):ℂ),?_⟩
  change (∫ x, ‖((Real.sqrt e)⁻¹:ℝ)*(cat d s x)‖^2)=1
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,integral_const_mul,sq_abs,inv_pow,
    Real.sq_sqrt he.le]
  exact inv_mul_cancel₀ he.ne'

private theorem numeric_gap (d : ℕ) (hd : 4≤d) :
    4*((8+(8:ℝ)⁻¹)/2)^d < 9/8*(Real.sqrt (width 8))^d-2 := by
  let a : ℝ := (8+(8:ℝ)⁻¹)/2
  let b := Real.sqrt (width 8)
  have ha : 1<a := by norm_num [a]
  have hab : a≤b := by
    apply (Real.le_sqrt (by norm_num [a]) (width_pos 8 (by norm_num)).le).mpr
    norm_num [a,width]
  change 4*a^d < 9/8*b^d-2
  induction d, hd using Nat.le_induction with
  | base =>
    dsimp [a,b]
    rw [show (4:ℕ)=2*2 by decide,pow_mul (Real.sqrt _) 2 2,Real.sq_sqrt (width_pos 8 (by norm_num)).le]
    norm_num [width]
  | succ d hd ih =>
    have h := mul_lt_mul_of_pos_right ih (by linarith : 0<a)
    have hb : 0≤b^d := pow_nonneg (Real.sqrt_nonneg _) _
    have u := mul_le_mul_of_nonneg_left hab hb
    rw [pow_succ,pow_succ]
    calc
      _ = 4*a^d*a := by ring
      _ < (9/8*b^d-2)*a := h
      _ = 9/8*(b^d*a)-2*a := by ring
      _ ≤ 9/8*(b^d*b)-2*a := sub_le_sub_right (mul_le_mul_of_nonneg_left u (by norm_num)) _
      _ < _ := by linarith

/-- The same fixed widths violate the proposed multiplier in each
dimension at least four. All inputs are normalized and both objectives
are genuine finite Lebesgue integrals. -/
theorem counterexample_from_four (d : ℕ) (hd : 4≤d) :
    let f := normalized d 8
    MemLp f 2 ∧ (∫ x, ‖f x‖^2)=1 ∧ Integrable (fun z => ‖wigner f z‖) ∧
      Integrable (fun z => Real.sqrt (Q f z)) ∧ area f < ∫ z, ‖wigner f z‖ := by
  let e := ∫ x, ‖cat d 8 x‖^2
  let c := (Real.sqrt e)⁻¹
  have ce : 0<c := inv_pos.mpr (Real.sqrt_pos.mpr (cat_energy_pos d 8 (by norm_num)))
  have W := wigner_lower d 8 (by norm_num)
  have B := area_upper d 8 (by norm_num)
  have raw := (B.2.trans_lt (numeric_gap d hd)).trans_le W.2
  have defn : normalized d 8 = fun x => (c:ℂ)*cat d 8 x := rfl
  have nw (z : Phase d) : ‖wigner (normalized d 8) z‖=c^2*‖wigner (cat d 8) z‖ := by
    rw [defn,cross_scale,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have nq (z : Phase d) : Real.sqrt (Q (normalized d 8) z)=c*Real.sqrt (Q (cat d 8) z) := by
    simp only [Q,Real.sqrt_sq (norm_nonneg _)]
    rw [defn,coherent_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ce]
  obtain ⟨hl,hm⟩ := normalized_info d 8 (by norm_num)
  refine ⟨hl,hm,?_,?_,?_⟩
  · simpa only [nw] using (show Integrable (fun z => c^2*‖wigner (cat d 8) z‖) from W.1.const_mul _)
  · simpa only [nq] using (show Integrable (fun z => c*Real.sqrt (Q (cat d 8) z)) from B.1.const_mul _)
  · simp_rw [nw,integral_const_mul]
    rw [defn,area_scale]
    exact mul_lt_mul_of_pos_left raw (sq_pos_of_pos ce)

/-- The concrete four-mode instance, using widths 8 and 1/8 and equal
positive coefficients. -/
theorem counterexample :
    let f := normalized 4 8
    MemLp f 2 ∧ (∫ x, ‖f x‖^2)=1 ∧ Integrable (fun z => ‖wigner f z‖) ∧
      Integrable (fun z => Real.sqrt (Q f z)) ∧ area f < ∫ z, ‖wigner f z‖ :=
  counterexample_from_four 4 le_rfl

#print axioms counterexample_from_four
#print axioms counterexample
end GagatsosFourMode
