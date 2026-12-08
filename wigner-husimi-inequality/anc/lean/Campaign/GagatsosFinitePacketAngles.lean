import Campaign.GagatsosTwelvePackets
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A finite squeezing parameter and true roots of unity for the
three-mode packet comparison. -/
noncomputable section
namespace GagatsosFinitePacketAngles
open Complex Real Finset

def root (K : ℕ) : ℂ := Complex.exp (2*Real.pi*I/K)
theorem primitive {K : ℕ} (hK : K≠0) : IsPrimitiveRoot (root K) K :=
  Complex.isPrimitiveRoot_exp K hK

def crossRatio (K : ℕ) (t : ℝ) : ℝ :=
  (2/Real.pi)/(K:ℝ) * ∑ j ∈ range (K-1), ‖1-(t:ℂ)^2*(root K)^(j+1)‖^(3/2:ℝ)

def sinTerm (K j : ℕ) : ℝ := (2*Real.sin (j*Real.pi/K))^(3/2:ℝ)

def radialLimit (K : ℕ) : ℝ := (2/Real.pi)/(K:ℝ) * ∑ j ∈ range (K-1),sinTerm K (j+1)

theorem finite_chord (t : ℝ) (z : ℂ) (hz : ‖z‖=1) : t*‖1-z‖ ≤ ‖1-(t:ℂ)^2*z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have hp : z.re*z.re+z.im*z.im=1 := by simp [←Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz]
  simp only [mul_pow,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,one_re,one_im,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]
  nlinarith only [sq_nonneg (1-t^2),congrArg (fun a : ℝ => (t^4-t^2)*a) hp]

private theorem on_circle (K j : ℕ) (hj : j≤K) (hK : 0<K) :
    ‖1-(root K)^j‖=2*Real.sin (j*Real.pi/K) := by
  have p : 0≤ (j:ℝ)*π/K := by positivity
  have high : (j:ℝ)*π/K≤π := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<K)]
    have h : (j:ℝ)≤K := by exact_mod_cast hj
    linarith only [mul_le_mul_of_nonneg_right h pi_pos.le]
  rw [norm_sub_rev,root,←Complex.exp_nat_mul]
  have e : (j:ℂ)*(2*↑π*I/K)=I*((2*(j:ℝ)*π/K:ℝ):ℂ) := by push_cast; ring
  rw [e,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_of_nonneg]
  · rw [show 2*(j:ℝ)*π/K/2=j*π/K by ring]
  · rw [show 2*(j:ℝ)*π/K/2=j*π/K by ring]
    exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_mem_Icc ⟨p,high⟩)

theorem retain_limit (K : ℕ) (hk : 0<K) (t : ℝ) (ht : 0<t) (h1 : t≤1) :
    t^2 * radialLimit K ≤ crossRatio K t := by
  have expbound : t^2≤t^(3/2:ℝ) := by
    rw [←Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge ht h1 (by norm_num)
  unfold radialLimit crossRatio
  rw [mul_left_comm,mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum; intro j hj
  let z := (root K)^(j+1)
  have hz : ‖z‖=1 := by dsimp [z]; rw [norm_pow,(primitive hk.ne').norm'_eq_one hk.ne',one_pow]
  have ar := Real.rpow_le_rpow (mul_nonneg ht.le (norm_nonneg (1-z))) (finite_chord t z hz)
    (by norm_num : (0:ℝ)≤3/2)
  rw [Real.mul_rpow ht.le (norm_nonneg _)] at ar
  have e : sinTerm K (j+1)=‖1-z‖^(3/2:ℝ) := by
    rw [sinTerm,on_circle K (j+1) (by have := mem_range.mp hj; omega) hk]
  rw [e]
  exact (mul_le_mul_of_nonneg_right expbound (Real.rpow_nonneg (norm_nonneg _) _)).trans ar

theorem twelve_limit : 1251/1250 < radialLimit 12 := by
  have e : radialLimit 12 = (2/π)*2^(3/2:ℝ)*(1/12)*
      ∑ j ∈ range 11,(Real.sin (((j+1:ℕ):ℝ)*π/12))^(3/2:ℝ) := by
    have point (j : ℕ) (hj : j∈range 11) : sinTerm 12 (j+1)=
        2^(3/2:ℝ)*(Real.sin (((j+1:ℕ):ℝ)*π/12))^(3/2:ℝ) := by
      unfold sinTerm
      apply Real.mul_rpow (by norm_num) (Real.sin_nonneg_of_mem_Icc ⟨by positivity,?_⟩)
      norm_num only [Nat.cast_ofNat,Nat.cast_succ]
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<12)]
      have h : (j:ℝ)+1≤12 := by exact_mod_cast (by have := mem_range.mp hj; omega : j+1≤12)
      linarith only [mul_le_mul_of_nonneg_right h pi_pos.le]
    unfold radialLimit
    norm_num only [Nat.reduceSub,Nat.cast_ofNat]
    rw [sum_congr rfl point,←mul_sum]; ring
  rw [e]; exact GagatsosTwelvePackets.twelve_packet_gap

/-- The physical finite filter has (1+t)/(1-t)=10^6. -/
def finiteFilter : ℝ := 999999/1000001

theorem twelve_finite : 1 < crossRatio 12 finiteFilter := by
  have h := mul_lt_mul_of_pos_left twelve_limit (sq_pos_of_pos (by norm_num [finiteFilter] : 0<finiteFilter))
  exact (lt_trans (by norm_num [finiteFilter]) h).trans_le
    (retain_limit 12 (by decide) finiteFilter (by norm_num [finiteFilter]) (by norm_num [finiteFilter]))



private def sinePolynomial (q : ℚ) : ℚ :=
  q-q^3/6+q^5/120-q^7/5040+q^9/362880-q^11/39916800+q^13/6227020800

private theorem sin_approx (q : ℚ) (hq : 0≤q) (h₂ : q≤2) :
    |Real.sin (q:ℝ)-(sinePolynomial q:ℝ)| ≤ 1/1000000 := by
  let w : ℂ := Complex.ofReal (q:ℝ)*I
  have nw : ‖w‖=(q:ℝ) := by
    change ‖Complex.ofReal (q:ℝ)*I‖=(q:ℝ)
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by exact_mod_cast hq)]
  have h := Complex.exp_bound' (x:=w) (n:=14) (by
    rw [nw]
    have hh : (q:ℝ)≤2 := by exact_mod_cast h₂
    norm_num; linarith)
  have re := (Complex.abs_im_le_norm _).trans h
  have ev : (∑ m ∈ range 14,w^m/m.factorial).im = (sinePolynomial q:ℝ) := by
    have im (n : ℕ) : ((q:ℂ)^n).im=0 := by rw [←Rat.cast_pow,Complex.ratCast_im]
    have re (n : ℕ) : ((q:ℂ)^n).re=(q:ℝ)^n := by rw [←Rat.cast_pow,Complex.ratCast_re,Rat.cast_pow]
    simp only [w,Complex.im_sum,mul_pow,←Complex.ofReal_pow]
    norm_num [sum_range_succ,Complex.div_ofNat_im,Complex.mul_im,
      Complex.I_pow_eq_pow_mod',Complex.I_sq,Complex.I_pow_three,sinePolynomial,im,re] ; ring
  rw [Complex.sub_im,ev,show (Complex.exp w).im=Real.sin (q:ℝ) from Complex.exp_ofReal_mul_I_im _,nw] at re
  apply re.trans
  have hpow := pow_le_pow_left₀ (show (0:ℝ)≤q by exact_mod_cast hq)
    (show (q:ℝ)≤2 by exact_mod_cast h₂) 14
  norm_num [Nat.factorial] at hpow ⊢
  linarith only [hpow]

private def sample (K j : ℕ) : ℚ := (j:ℚ)*3.141592/K

private theorem sample_error (K j : ℕ) (hK : 0<K) (hj : 2*j≤K) :
    |Real.sin ((j:ℝ)*π/K)-(sinePolynomial (sample K j):ℝ)| ≤ 2/1000000 := by
  have hk : (0:ℝ)<K := by exact_mod_cast hK
  have h : 2*(j:ℝ)≤K := by exact_mod_cast hj
  have low := Real.pi_gt_d6
  have high := Real.pi_lt_d6
  have err : |(j:ℝ)*π/K-(sample K j:ℝ)| ≤ 1/1000000 := by
    dsimp [sample]; push_cast
    rw [←sub_div,abs_div,abs_of_pos hk,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (by linarith : 0≤π-3.141592),div_le_iff₀ hk]
    nlinarith only [mul_le_mul_of_nonneg_left high.le (Nat.cast_nonneg (α:=ℝ) j),h,Nat.cast_nonneg (α:=ℝ) j]
  have ha := (Real.abs_sin_sub_sin_le ((j:ℝ)*π/K) ((sample K j):ℝ)).trans err
  have hb := sin_approx (sample K j) (by unfold sample; positivity) (by
    unfold sample
    rw [div_le_iff₀ (by exact_mod_cast hK : (0:ℚ)<K)]
    have hq : 2*(j:ℚ)≤K := by exact_mod_cast hj
    linarith [Nat.cast_nonneg (α:=ℚ) j])
  exact (abs_sub_le _ (Real.sin (sample K j:ℝ)) _).trans (by linarith only [ha,hb])

private lemma lower_term (K j : ℕ) (r y : ℚ) (hk : 0<K) (hj : 2*j≤K)
    (hr : 0≤r) (hs : r≤2*(sinePolynomial (sample K j)-2/1000000)) (hy : y^2 ≤ r^3) :
    (y:ℝ) ≤ sinTerm K j := by
  have er := (abs_le.mp (sample_error K j hk hj)).1
  have hs' : (r:ℝ)≤2*((sinePolynomial (sample K j):ℝ)-2/1000000) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hs
    push_cast at h
    exact h
  unfold sinTerm
  have lb : (r:ℝ)≤2*Real.sin ((j:ℝ)*π/K) := by linarith
  have p : 0≤2*Real.sin ((j:ℝ)*π/K) := (by exact_mod_cast hr : (0:ℝ)≤r).trans lb
  apply le_of_sq_le_sq _ (Real.rpow_nonneg p _)
  rw [←Real.rpow_two ((2*Real.sin _)^(3/2:ℝ)),←Real.rpow_mul p,show (3/2:ℝ)*2=3 by norm_num,Real.rpow_ofNat]
  exact (by exact_mod_cast hy : (y:ℝ)^2≤(r:ℝ)^3).trans (pow_le_pow_left₀ (by exact_mod_cast hr) lb 3)

private lemma upper_term (K j : ℕ) (r y : ℚ) (hk : 0<K) (hj : 2*j≤K)
    (hy : 0≤y) (hs : 2*(sinePolynomial (sample K j)+2/1000000)≤r) (hr : r^3 ≤ y^2) :
    sinTerm K j ≤ (y:ℝ) := by
  have er := (abs_le.mp (sample_error K j hk hj)).2
  have hs' : 2*((sinePolynomial (sample K j):ℝ)+2/1000000) ≤ r := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hs
    push_cast at h
    exact h
  have a : (j:ℝ)*π/K≤π := by
    rw [div_le_iff₀ (by exact_mod_cast hk : (0:ℝ)<K)]
    have t : (j:ℝ)≤K := by exact_mod_cast (by omega : j≤K)
    linarith only [mul_le_mul_of_nonneg_right t pi_pos.le]
  have p : 0≤2*Real.sin ((j:ℝ)*π/K) := mul_nonneg (by norm_num) (sin_nonneg_of_mem_Icc ⟨by positivity,a⟩)
  have ub : 2*Real.sin ((j:ℝ)*π/K) ≤ r := by linarith
  unfold sinTerm
  apply le_of_sq_le_sq _ (by exact_mod_cast hy)
  rw [←Real.rpow_two ((2*Real.sin _)^(3/2:ℝ)),←Real.rpow_mul p,show (3/2:ℝ)*2=3 by norm_num,Real.rpow_ofNat]
  exact (pow_le_pow_left₀ p ub 3).trans (by exact_mod_cast hr)

private theorem radial_symm (K j : ℕ) (hj : j≤K) (hk : K≠0) : sinTerm K (K-j)=sinTerm K j := by
  unfold sinTerm
  rw [Nat.cast_sub hj,show ((K:ℝ)-j)*π/K=π-j*π/K by field_simp,Real.sin_pi_sub]

set_option maxRecDepth 4000 in
theorem ten_limit : 10002/10000 < radialLimit 10 := by
  have h₁ := lower_term 10 1 (6180/10000) (4858/10000) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₂ := lower_term 10 2 (11755/10000) (12744/10000) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₃ := lower_term 10 3 (16180/10000) (20581/10000) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₄ := lower_term 10 4 (19021/10000) (26233/10000) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₅ : (28284:ℝ)/10000≤sinTerm 10 5 := by
    unfold sinTerm
    norm_num only [Nat.cast_ofNat]
    rw [show 5*π/10=π/2 by ring,Real.sin_pi_div_two,mul_one,Real.rpow_div_two_eq_sqrt _ (by norm_num),Real.rpow_ofNat]
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have lb : 14142/10000 ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [pow_succ, sq]; linarith
  have sum : (157116:ℝ)/10000 ≤ ∑ j ∈ range 9,sinTerm 10 (j+1) := by
    norm_num only [sum_range_succ,sum_range_zero,Nat.reduceAdd,zero_add]
    rw [show sinTerm 10 6=sinTerm 10 4 from radial_symm 10 4 (by decide) (by decide),
      show sinTerm 10 7=sinTerm 10 3 from radial_symm 10 3 (by decide) (by decide),
      show sinTerm 10 8=sinTerm 10 2 from radial_symm 10 2 (by decide) (by decide),
      show sinTerm 10 9=sinTerm 10 1 from radial_symm 10 1 (by decide) (by decide)]
    push_cast at h₁ h₂ h₃ h₄
    linarith only [h₁,h₂,h₃,h₄,h₅]
  unfold radialLimit
  norm_num only [Nat.reduceSub,Nat.cast_ofNat]
  have h : (10002:ℝ)/10000*(5*π)<∑ j ∈ range 9,sinTerm 10 (j+1) :=
    lt_of_lt_of_le (by linarith only [pi_lt_d4]) sum
  calc
    _ < (∑ j ∈ range 9,sinTerm 10 (j+1))/(5*π) := by
      apply (lt_div_iff₀ (by positivity : 0<5*π)).mpr
      convert h using 1; norm_num
    _ = _ := by ring

theorem ten_finite : 1 < crossRatio 10 finiteFilter := by
  have h := mul_lt_mul_of_pos_left ten_limit (sq_pos_of_pos (by norm_num [finiteFilter] : 0<finiteFilter))
  exact (lt_trans (by norm_num [finiteFilter]) h).trans_le
    (retain_limit 10 (by decide) finiteFilter (by norm_num [finiteFilter]) (by norm_num [finiteFilter]))

set_option maxRecDepth 4000 in
theorem nine_limit : radialLimit 9 < 1 := by
  have h₁ := upper_term 9 1 (6841/10000) (5659/10000) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₂ := upper_term 9 2 (12856/10000) (14577/10000) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₃ := upper_term 9 3 (17321/10000) (22797/10000) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₄ := upper_term 9 4 (19697/10000) (27644/10000) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have sum : (∑ j ∈ range 8,sinTerm 9 (j+1)) ≤ (141354:ℝ)/10000 := by
    norm_num only [sum_range_succ,sum_range_zero,Nat.reduceAdd,zero_add]
    rw [show sinTerm 9 5=sinTerm 9 4 from radial_symm 9 4 (by decide) (by decide),
      show sinTerm 9 6=sinTerm 9 3 from radial_symm 9 3 (by decide) (by decide),
      show sinTerm 9 7=sinTerm 9 2 from radial_symm 9 2 (by decide) (by decide),
      show sinTerm 9 8=sinTerm 9 1 from radial_symm 9 1 (by decide) (by decide)]
    push_cast at h₁ h₂ h₃ h₄
    linarith only [h₁,h₂,h₃,h₄]
  unfold radialLimit
  norm_num only [Nat.reduceSub,Nat.cast_ofNat]
  calc
    _ = (∑ j ∈ range 8,sinTerm 9 (j+1))/(9*π/2) := by ring
    _ < 1 := (div_lt_one (by positivity)).mpr (sum.trans_lt (by linarith only [pi_gt_d6]))

#print axioms twelve_finite
#print axioms ten_finite
#print axioms nine_limit
end GagatsosFinitePacketAngles
