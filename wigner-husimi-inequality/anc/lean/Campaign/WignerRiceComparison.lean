import Campaign.WignerRiceMixture
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The complete strict radial inequality for an arbitrary displaced circular
Gaussian, using the actual planar integral and the noncentral chi mixture law. -/
noncomputable section
namespace WignerRiceComparison
open Set MeasureTheory Finset WignerRiceMixture WignerRiceCoefficients

private theorem norm_gamma (k : ℕ) :
    Real.sqrt 2 * Real.Gamma ((k:ℝ)+3/2) = k.factorial*m k := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_add,Nat.factorial_zero,Nat.cast_one,one_mul,m,b,Rat.cast_one,mul_one]
    rw [show (3/2:ℝ)=1/2+1 by norm_num, Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq,
      Real.sqrt_div Real.pi_pos.le]
    have e := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    field_simp
    nlinarith only [e, congrArg (fun x : ℝ => x*Real.sqrt Real.pi) e]
  | succ k ih =>
    have step : m (k+1) = m k*((2*k+3:ℝ)/(2*k+2)) := by dsimp [m,b]; push_cast; ring
    rw [Nat.cast_succ,show (k:ℝ)+1+3/2=(k+3/2)+1 by ring,
      Real.Gamma_add_one (by positivity),Nat.factorial_succ,step]
    push_cast
    rw [mul_left_comm (Real.sqrt 2),ih]
    field_simp

theorem gamma_radius (k : ℕ) : gammaMean (fun s => Real.sqrt (2*s)) k = m k := by
  have e := Real.Gamma_eq_integral (s:=(k:ℝ)+3/2) (by positivity)
  have val : (∫ s in Ioi 0, Real.sqrt (2*s)*Real.exp (-s)*s^k) =
      Real.sqrt 2*Real.Gamma ((k:ℝ)+3/2) := by
    rw [e,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hp : 0<s := hs
    dsimp only
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_eq_rpow s,
      show (k:ℝ)+3/2-1=(k:ℝ)+1/2 by ring,Real.rpow_add hp,Real.rpow_natCast]
    ring
  rw [gammaMean,val,norm_gamma,mul_div_cancel_left₀ _ (by positivity)]

private def G (k : ℕ) (s : ℝ) := Real.exp (-s)*s^k

private theorem integral_G (k : ℕ) : (∫ s in Ioi 0,G k s) = k.factorial := by
  rw [←Real.Gamma_nat_eq_factorial,Real.Gamma_eq_integral (by positivity)]
  simp [G]

private theorem integrable_G (k : ℕ) : IntegrableOn (G k) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_G]
  positivity

private def deficit (k : ℕ) (s : ℝ) :=
  (Ioc (0:ℝ) (1/2)).indicator (fun t => (1-2*t)*t^k) s

private theorem integral_deficit (k : ℕ) :
    (∫ s in Ioi 0, deficit k s) = (1/2:ℝ)^(k+1)/((k+1)*(k+2)) := by
  unfold deficit
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (fun _ h => h.1),←intervalIntegral.integral_of_le (by norm_num)]
  have e (s : ℝ) : (1-2*s)*s^k = s^k-2*s^(k+1) := by rw [pow_succ]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul,
    integral_pow,integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_succ]
  rw [pow_succ (1/2:ℝ) (k+1)]
  field_simp
  ring

private theorem integrable_deficit (k : ℕ) : IntegrableOn (deficit k) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_deficit]; positivity

theorem gamma_absolute_upper (k : ℕ) :
    gammaMean (fun s => |2*s-1|) k ≤ 2*k+1+1/((2:ℝ)^k*(k+2).factorial) := by
  let f := fun s : ℝ => 2*G (k+1) s - G k s + 2*deficit k s
  have hi : IntegrableOn f (Ioi 0) :=
    (((integrable_G _).const_mul 2).sub (integrable_G _)).add ((integrable_deficit _).const_mul 2)
  have m : (∫ s in Ioi 0, |2*s-1| * Real.exp (-s)*s^k) ≤ ∫ s in Ioi 0,f s := by
    refine integral_mono_of_nonneg ?_ hi ?_
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
      change 0 ≤ |2*s-1| *Real.exp (-s)*s^k
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (pow_nonneg hs.le _)
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
      have hs' : 0<s := hs
      dsimp only [f,G]
      by_cases ht : s≤1/2
      · rw [abs_of_nonpos (by linarith),deficit,indicator_of_mem (show s∈Ioc 0 (1/2:ℝ) from ⟨hs',ht⟩),pow_succ]
        have b := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs'.le))
          (mul_nonneg (show 0≤1-2*s by linarith) (pow_nonneg hs'.le k))
        linarith only [b]
      · rw [abs_of_nonneg (by linarith),deficit,indicator_of_notMem (show s∉Ioc 0 (1/2:ℝ) from fun h => ht h.2),pow_succ]
        exact le_of_eq (by ring)
  simp only [f] at m
  have hd : IntegrableOn (fun s => 2*G (k+1) s-G k s) (Ioi 0) :=
    ((integrable_G (k+1)).const_mul 2).sub (integrable_G k)
  rw [integral_add hd ((integrable_deficit k).const_mul 2),
    integral_sub ((integrable_G (k+1)).const_mul 2) (integrable_G k),integral_const_mul,integral_const_mul,
    integral_G,integral_G,integral_deficit] at m
  unfold gammaMean
  apply (div_le_iff₀ (by positivity : (0:ℝ)<k.factorial)).mpr
  apply m.trans
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,one_div_pow,pow_succ]
  apply le_of_eq
  field_simp
  ring



private theorem binomial_linear (n : ℕ) :
    ∑ k ∈ range (n+1), (n.choose k:ℝ)*(2*k+1) = ((n:ℝ)+1)*2^n := by
  have S : ∑ k ∈ range (n+1), (n.choose k:ℝ) = 2^n := by exact_mod_cast Nat.sum_range_choose n
  have eq : ∑ k ∈ range (n+1), (n.choose k:ℝ)*(k:ℝ) =
      ∑ k ∈ range (n+1), (n.choose k:ℝ)*((n-k:ℕ):ℝ) := by
    conv_lhs => rw [←sum_range_reflect]
    apply sum_congr rfl
    intro k hk
    simp only [Nat.add_sub_cancel_right]
    rw [Nat.choose_symm (by have := mem_range.mp hk; omega)]
  calc
    _ = (∑ k ∈ range (n+1), (n.choose k:ℝ)*(k:ℝ)) +
          ∑ k ∈ range (n+1), (n.choose k:ℝ)*((k:ℝ)+1) := by
      rw [←sum_add_distrib]; apply sum_congr rfl; intro k _; ring
    _ = ((n:ℝ)+1) * ∑ k ∈ range (n+1), (n.choose k:ℝ) := by
      rw [eq,←sum_add_distrib,mul_sum]; apply sum_congr rfl; intro k hk
      rw [Nat.cast_sub (by have := mem_range.mp hk; omega)]; ring
    _ = _ := by rw [S]

private def W (x : ℝ) (k : ℕ) : ℝ := x^k/k.factorial
private def conv (v w : ℕ→ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1), (n.choose k:ℝ)*(v k*w (n-k))

private theorem product (x : ℝ) (v w : ℕ→ℝ) (a b : ℝ)
    (va : HasSum (fun k => W x k*v k) a) (wb : HasSum (fun k => W x k*w k) b) :
    HasSum (fun n => W x n*conv v w n) (a*b) := by
  have law := hasSum_sum_range_mul_of_summable_norm va.summable.norm wb.summable.norm
  rw [va.tsum_eq,wb.tsum_eq] at law
  apply law.congr_fun
  intro n
  dsimp [conv]; rw [mul_sum]; apply sum_congr rfl; intro k hk
  have le : k≤n := by have := mem_range.mp hk; omega
  have hfac : ((n.choose k:ℝ)*k.factorial*(n-k).factorial) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  have xp : x^n=x^k*x^(n-k) := by rw [←pow_add,Nat.add_sub_of_le le]
  dsimp [W]; rw [xp,←hfac]
  field_simp [Nat.factorial_ne_zero,Nat.choose_ne_zero le]

/-- The absolute quadratic Wigner profile is strictly dominated by the
square of the mean radial Husimi amplitude, for all complex offsets. -/
theorem rice_strict (a : ℂ) :
    gaussian a (fun s => |2*s-1|) < (gaussian a (fun s => Real.sqrt (2*s)))^2 := by
  let x := ‖a‖^2
  let v := gammaMean (fun s => |2*s-1|)
  have hx : 0≤x := sq_nonneg _
  have absLaw : HasSum (fun k => W x k * v k) (Real.exp x * gaussian a (fun s => |2*s-1|)) := by
    apply gaussian_mixture a _ (by fun_prop) 2 (by norm_num)
    intro s hs
    rw [abs_abs,abs_le]; constructor <;> linarith
  have meanLaw : HasSum (fun k => W x k*m k) (Real.exp x*gaussian a (fun s => Real.sqrt (2*s))) := by
    simp_rw [←gamma_radius]
    apply gaussian_mixture a _ (by fun_prop) 1 (by norm_num)
    intro s hs
    rw [abs_of_nonneg (Real.sqrt_nonneg _),one_mul]
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith [sq_nonneg s]
  have expLaw : HasSum (fun k => W x k*(fun _ : ℕ => (1:ℝ)) k) (Real.exp x) := by
    simpa only [W,mul_one,Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have cauchyA := product x v (fun _ => 1) _ _ absLaw expLaw
  have cauchyB := product x m m _ _ meanLaw meanLaw
  have lt (n : ℕ) : conv v (fun _ => 1) n < conv m m n := by
    apply lt_of_le_of_lt _ (coefficient_pos n)
    dsimp [conv]
    rw [←binomial_linear,←sum_add_distrib]
    apply sum_le_sum
    intro k _
    have val := mul_le_mul_of_nonneg_left (gamma_absolute_upper k) (Nat.cast_nonneg (α:=ℝ) (n.choose k))
    simpa only [v,mul_one,mul_add,mul_one_div] using val
  have comp (n : ℕ) : W x n*conv v (fun _ => 1) n ≤ W x n*conv m m n :=
    mul_le_mul_of_nonneg_left (lt n).le (div_nonneg (pow_nonneg hx _) (by positivity))
  have s := Summable.tsum_lt_tsum comp (i:=0) (show W x 0*conv v (fun _ => 1) 0 < W x 0*conv m m 0 by
    simpa [W] using lt 0) cauchyA.summable cauchyB.summable
  rw [cauchyA.tsum_eq,cauchyB.tsum_eq] at s
  apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos (Real.exp_pos x))).mp
  convert s using 1 <;> ring

#print axioms rice_strict
end WignerRiceComparison
