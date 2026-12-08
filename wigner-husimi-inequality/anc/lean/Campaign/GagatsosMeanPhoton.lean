import Campaign.GagatsosGrowingDimension

/-! The mean total photon number of the same growing-dimensional states, computed from
the physical annihilation operators (x_j + ∂_j)/√2 at ℏ=1. -/
noncomputable section
namespace GagatsosMeanPhoton
open MeasureTheory Complex Finset Filter GagatsosProductPhase GagatsosFourMode GagatsosGaussianPackets
open scoped Topology
variable {d:ℕ}

def annihilate (f:Position d→ℂ) (i:Fin d) (x:Position d) : ℂ :=
  ((Real.sqrt 2:ℂ)⁻¹)*(deriv (fun y:ℝ=>f (Function.update x i y)) (x i)+(x i:ℂ)*f x)
def meanNumber (f:Position d→ℂ) := ∑ i:Fin d, ∫x:Position d, ‖annihilate f i x‖^2

private theorem packet_derivative (s x:ℝ) :
    HasDerivAt (packet s) (((-x/s^2:ℝ):ℂ)*packet s x) x := by
  have h := (((((hasDerivAt_pow 2 x).neg.div_const (2*s^2)).exp).const_mul (amplitude s))).ofReal_comp
  unfold packet
  convert h using 1
  simp only [Pi.neg_apply]; push_cast; ring

private theorem product_split (s:ℝ) (x:Position d) (i:Fin d) (y:ℝ) :
    broad d s (Function.update x i y)=packet s y * ∏j ∈ univ.erase i, packet s (x j) := by
  unfold broad productState
  rw [←mul_prod_erase univ (fun j=>packet s ((Function.update x i y) j)) (mem_univ i),Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

private theorem broad_derivative (s : ℝ) (x:Position d) (i:Fin d) :
    HasDerivAt (fun y:ℝ => broad d s (Function.update x i y)) (((-x i/s^2:ℝ):ℂ)*broad d s x) (x i) := by
  let a := ∏ j∈univ.erase i,packet s (x j)
  have h := (packet_derivative s (x i)).mul_const a
  simp_rw [product_split]
  change HasDerivAt (fun y:ℝ=>packet s y*a) _ _
  convert h using 1
  have e : broad d s x=packet s (x i)*a := by simpa only [Function.update_eq_self] using product_split s x i (x i)
  rw [e]; ring

private def K (s:ℝ) := (1-s⁻¹^2)/(Real.sqrt 2)

theorem broad_annihilate (s:ℝ) (i:Fin d) (x:Position d) :
    annihilate (broad d s) i x = (K s:ℂ)*(x i:ℂ)*broad d s x := by
  rw [annihilate,(broad_derivative s x i).deriv]
  dsimp [K]; push_cast; ring

def scaledWave (d:ℕ) (t c:ℝ) (x:Position d) := (c:ℂ)*GagatsosDilution.signedWave d 8 t x

private theorem scaled_deriv (d:ℕ) (t c:ℝ) (x:Position d) (i:Fin d) :
    HasDerivAt (fun y:ℝ=>scaledWave d t c (Function.update x i y))
      ((c:ℂ)*((((-x i/1^2:ℝ):ℂ)*broad d 1 x)+
      (t:ℂ)*I*((((-x i/8^2:ℝ):ℂ)*broad d 8 x)+
        (((-x i/(8⁻¹)^2:ℝ):ℂ)*broad d 8⁻¹ x)))) (x i) := by
  have B := (broad_derivative 8 x i).add (broad_derivative 8⁻¹ x i)
  have F := (broad_derivative 1 x i).add (B.const_mul ((t:ℂ)*I))
  exact F.const_mul ((c):ℂ)

theorem annihilate_scaled (d:ℕ) (t c:ℝ) (x:Position d) (i:Fin d) :
    annihilate (scaledWave d t c) i x =
      ((c:ℂ)*(t:ℂ)*I)*
        (annihilate (broad d 8) i x+annihilate (broad d 8⁻¹) i x) := by
  rw [annihilate,(scaled_deriv d t c x i).deriv,broad_annihilate,broad_annihilate]
  simp only [scaledWave,GagatsosDilution.signedWave,
    GagatsosDilution.vacuum,cat,Pi.add_apply,K]
  push_cast; ring

private theorem integrable_moment (s:ℝ) (hs:0<s) : Integrable (fun x:ℝ => x^2 * ‖packet s x‖^2) := by
  have hr := integrable_rpow_mul_exp_neg_mul_sq (show 0<s⁻¹^2 from sq_pos_of_pos (inv_pos.mpr hs)) (by norm_num : (-1:ℝ)<2)
  simp only [Real.rpow_two] at hr
  apply (hr.const_mul ((amplitude s)^2)).congr
  filter_upwards with x
  rw [packet,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,← Real.exp_nat_mul]
  norm_cast
  have e : (2:ℝ)*(-(x^2)/(2*s^2))= -(s⁻¹^2)*x^2 := by ring
  rw [e]; ring

private def moment (s:ℝ) := ∫x:ℝ, x^2 * ‖packet s x‖^2

private def coord (s:ℝ) (i j:Fin d) (x:ℝ) := (if j=i then x^2 else 1)*‖packet s x‖^2

private theorem coord_form (s:ℝ) (i:Fin d) (x:Position d) :
    (x i)^2*‖broad d s x‖^2=∏ j,coord s i j (x j) := by
  simp only [coord,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,broad,productState,norm_prod,Finset.prod_pow]

private theorem coord_int (s:ℝ) (hs:0<s) (i j:Fin d) : Integrable (coord s i j) := by
  by_cases e:j=i
  · unfold coord; simp only [ite_eq_left e]; exact integrable_moment s hs
  · unfold coord; simp only [ite_eq_right e,one_mul]
    exact (memLp_two_iff_integrable_sq_norm (packet_memLp s hs).aestronglyMeasurable).1 (packet_memLp s hs)

private theorem raw_moment (s:ℝ) (hs:0<s) (i:Fin d) :
    (∫x:Position d, (x i)^2*‖broad d s x‖^2)=moment s := by
  simp_rw [coord_form]
  change (∫ x:Position d, ∏j, coord s i j (x j) ∂Measure.pi (fun _ => volume))=_
  rw [integral_fintype_prod_eq_prod (fun j=>coord s i j)]
  have ev (j:Fin d) : (∫y:ℝ, coord s i j y)=(if j=i then moment s else 1) := by
    by_cases e:j=i
    · simp only [coord,ite_eq_left e,moment]
    · simp only [coord,ite_eq_right e,one_mul,packet_mass s hs]
  simp_rw [ev]
  simp

private theorem ann_point (s : ℝ) (i:Fin d) (x:Position d) :
    ‖annihilate (broad d s) i x‖^2 = K s^2 *((x i)^2*‖broad d s x‖^2) := by
  rw [broad_annihilate]
  simp [mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_assoc]

private theorem ann_int (s:ℝ) (hs:0<s) (i:Fin d) :
    Integrable (fun x:Position d=>‖annihilate (broad d s) i x‖^2) := by
  simp_rw [ann_point,coord_form]
  exact (Integrable.fintype_prod_dep (fun j=>coord_int s hs i j)).const_mul _

private theorem ann_mass (s:ℝ) (hs:0<s) (i:Fin d) :
    (∫x:Position d,‖annihilate (broad d s) i x‖^2)=K s^2*moment s := by
  simp_rw [ann_point,integral_const_mul,raw_moment s hs i]

def boundConstant : ℝ := 2*(K 8^2*moment 8+K 8⁻¹^2*moment 8⁻¹)

private theorem chosen_sq (d:ℕ) : GagatsosGrowingDimension.chosen d^2=(1/5:ℝ)^d := by
  have h := (Classical.choose_spec (GagatsosDilution.mass_sign (d:=d) 8 (GagatsosGrowingDimension.coeff d) (by norm_num))).1
  change GagatsosGrowingDimension.chosen d=GagatsosGrowingDimension.coeff d ∨
    GagatsosGrowingDimension.chosen d= -GagatsosGrowingDimension.coeff d at h
  have v : (GagatsosGrowingDimension.coeff d)^2=(1/5:ℝ)^d := by
    unfold GagatsosGrowingDimension.coeff GagatsosGrowingDimension.atten
    rw [←pow_mul,Nat.mul_comm d 2,pow_mul,inv_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rcases h with h|h <;> simp [h,v]

private theorem scaled_component_bound (d:ℕ) (t c:ℝ) (i:Fin d) (x:Position d) :
    ‖annihilate (scaledWave d t c) i x‖^2 ≤
      (2*(c)^2*t^2)*
        (‖annihilate (broad d 8) i x‖^2+‖annihilate (broad d 8⁻¹) i x‖^2) := by
  let a := annihilate (broad d 8) i x
  let b := annihilate (broad d 8⁻¹) i x
  have sum : ‖a+b‖^2≤2*(‖a‖^2+‖b‖^2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2,sq_nonneg (‖a‖-‖b‖)]
  rw [annihilate_scaled]
  simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  exact (mul_le_mul_of_nonneg_left sum (mul_nonneg (sq_nonneg _) (by positivity))).trans_eq (by dsimp [a,b]; ring)

theorem integrable_scaled (d:ℕ) (t c:ℝ) (i:Fin d) :
    Integrable (fun x:Position d=>‖annihilate (scaledWave d t c) i x‖^2) := by
  let F := fun x:Position d=>‖annihilate (scaledWave d t c) i x‖^2
  have fc : Continuous F := by
    unfold F
    simp_rw [annihilate_scaled,broad_annihilate]
    unfold broad productState packet; fun_prop
  apply (((ann_int 8 (by norm_num) i).add (ann_int 8⁻¹ (by norm_num) i)).const_mul
    (2*(c)^2*t^2)).mono' fc.aestronglyMeasurable
  exact ae_of_all _ fun x => by simpa only [F,Real.norm_of_nonneg (sq_nonneg _),Pi.add_apply] using scaled_component_bound d t c i x

theorem scaled_total (d:ℕ) (t c:ℝ) : meanNumber (scaledWave d t c) ≤
    (c)^2 * ((d:ℝ)*t^2) * boundConstant := by
  have hi (i:Fin d) : (∫x:Position d,‖annihilate (scaledWave d t c) i x‖^2) ≤
    (c)^2*t^2*boundConstant := by
    have h := integral_mono (integrable_scaled d t c i)
      (((ann_int 8 (by norm_num) i).add (ann_int 8⁻¹ (by norm_num) i)).const_mul (2*(c)^2*t^2)) (scaled_component_bound d t c i)
    rw [integral_const_mul,integral_add' (ann_int 8 (by norm_num) i) (ann_int 8⁻¹ (by norm_num) i),
      ann_mass 8 (by norm_num),ann_mass 8⁻¹ (by norm_num)] at h
    exact h.trans_eq (by unfold boundConstant; ring)
  have B := sum_le_sum (s:=univ) (fun i _=>hi i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at B
  exact B.trans_eq (by ring)

theorem boundConstant_nonneg : 0≤boundConstant := by
  have m (s:ℝ) : 0≤moment s := integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  dsimp [boundConstant]
  exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (sq_nonneg _) (m _)) (mul_nonneg (sq_nonneg _) (m _)))

theorem parameter_bound (d:ℕ) (t c:ℝ) (hc:|c|≤1) :
    meanNumber (scaledWave d t c) ≤ boundConstant*(d:ℝ)*t^2 := by
  have c0 : c^2≤1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg c) hc 2
  have lo := mul_le_mul_of_nonneg_right c0 (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg t))
  exact (scaled_total d t c).trans ((mul_le_mul_of_nonneg_right lo boundConstant_nonneg).trans_eq (by ring))

theorem integrable_component (d:ℕ) (i:Fin d) :
    Integrable (fun x:Position d=>‖annihilate (GagatsosGrowingDimension.state d) i x‖^2) :=
  integrable_scaled d (GagatsosGrowingDimension.chosen d) (GagatsosGrowingDimension.c d) i

theorem total_bound (d:ℕ) : meanNumber (GagatsosGrowingDimension.state d) ≤
    (GagatsosGrowingDimension.c d)^2 * ((d:ℝ)*(1/5:ℝ)^d) * boundConstant := by
  have h := scaled_total d (GagatsosGrowingDimension.chosen d) (GagatsosGrowingDimension.c d)
  rwa [chosen_sq] at h

/-- The same normalized states whose physical Wigner variation diverges and whose
Husimi area tends to one have vanishing mean total photon number. -/
theorem mean_total_photon_tends_zero : Tendsto (fun d => meanNumber (GagatsosGrowingDimension.state d)) atTop (𝓝 0) := by
  have L := tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ)≤1/5) (by norm_num : (1/5:ℝ)<1)
  apply squeeze_zero (fun _=>sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _) total_bound
  simpa only [one_pow,one_mul,zero_mul] using ((GagatsosGrowingDimension.c_tends.pow 2).mul L).mul_const boundConstant

end GagatsosMeanPhoton
