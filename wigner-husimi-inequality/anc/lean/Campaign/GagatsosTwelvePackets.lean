import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exact strict certificate for the twelve-angle constant in three modes. -/
noncomputable section
namespace GagatsosTwelvePackets
open Real Finset

private def term (j : ℕ) : ℝ := (2*sin (j*π/12))^(3/2:ℝ)

/-- A rational lower bound on the base and an integer-power comparison
suffice to bound its three-halves power. -/
private lemma power_lower (x r y : ℝ) (hr : 0≤r) (hx : r≤x) (hy : y^2≤r^3) :
    y≤x^(3/2:ℝ) := by
  have pos := hr.trans hx
  apply le_of_sq_le_sq _ (Real.rpow_nonneg pos _)
  rw [←Real.rpow_two (x^(3/2:ℝ)),←Real.rpow_mul pos,show (3/2:ℝ)*2=3 by norm_num,Real.rpow_ofNat]
  exact hy.trans (pow_le_pow_left₀ hr hx 3)

private theorem six_bounds :
    3723/10000 ≤ term 1 ∧ 1 ≤ term 2 ∧ 16817/10000 ≤ term 3 ∧
    22794/10000 ≤ term 4 ∧ 26849/10000 ≤ term 5 ∧ 28284/10000 ≤ term 6 := by
  have s2 : (14142:ℝ)/10000 ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have s3 : (173205:ℝ)/100000 ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have minus := mul_le_mul s2 (sub_le_sub_right s3 1) (by norm_num) (Real.sqrt_nonneg _)
  have plus := mul_le_mul s2 (add_le_add_right s3 1) (by norm_num) (Real.sqrt_nonneg _)
  unfold term
  refine ⟨power_lower _ (5176/10000) _ (by norm_num) ?_ (by norm_num),
    power_lower _ 1 _ (by norm_num) ?_ (by norm_num),
    power_lower _ (14142/10000) _ (by norm_num) ?_ (by norm_num),
    power_lower _ (17320/10000) _ (by norm_num) ?_ (by norm_num),
    power_lower _ (19318/10000) _ (by norm_num) ?_ (by norm_num),
    power_lower _ 2 _ (by norm_num) ?_ (by norm_num)⟩
  all_goals norm_num only [Nat.cast_one,Nat.cast_ofNat]
  · rw [show (1:ℝ)*π/12=π/4-π/6 by ring,sin_sub,sin_pi_div_four,cos_pi_div_four,
      sin_pi_div_six,cos_pi_div_six]; linarith only [minus]
  · rw [show (2:ℝ)*π/12=π/6 by ring,sin_pi_div_six]; norm_num
  · rw [show (3:ℝ)*π/12=π/4 by ring,sin_pi_div_four]; linarith
  · rw [show (4:ℝ)*π/12=π/3 by ring,sin_pi_div_three]; linarith
  · rw [show (5:ℝ)*π/12=π/4+π/6 by ring,sin_add,sin_pi_div_four,cos_pi_div_four,
      sin_pi_div_six,cos_pi_div_six]; linarith only [plus]
  · rw [show (6:ℝ)*π/12=π/2 by ring,sin_pi_div_two]; norm_num

private theorem mirror (j : ℕ) (hj : j≤12) : term (12-j)=term j := by
  unfold term
  rw [Nat.cast_sub hj,Nat.cast_ofNat,show ((12:ℝ)-j)*π/12=π-(j:ℝ)*π/12 by ring,sin_pi_sub]

private theorem sum_bound : (188650:ℝ)/10000 ≤ ∑ j ∈ range 11, term (j+1) := by
  obtain ⟨a,b,c,d,e,f⟩ := six_bounds
  have m7 : term 7=term 5 := mirror 5 (by decide)
  have m8 : term 8=term 4 := mirror 4 (by decide)
  have m9 : term 9=term 3 := mirror 3 (by decide)
  have m10 : term 10=term 2 := mirror 2 (by decide)
  have m11 : term 11=term 1 := mirror 1 (by decide)
  norm_num only [sum_range_succ,sum_range_zero,Nat.reduceAdd,zero_add]
  rw [m7,m8,m9,m10,m11]
  linarith only [a,b,c,d,e,f]

/-- The twelve-packet three-mode limit exceeds 1.0008, uniformly clear of 1.
All square roots and fractional powers in the displayed sum are the real ones. -/
theorem twelve_packet_gap :
    (1251:ℝ)/1250 < (2/Real.pi)*2^(3/2:ℝ)*(1/12)*
      ∑ j ∈ range 11, (Real.sin (((j+1:ℕ):ℝ)*Real.pi/12))^(3/2:ℝ) := by
  have fact : (∑ j ∈ range 11,term (j+1)) =
      2^(3/2:ℝ)*∑ j ∈ range 11, (sin (((j+1:ℕ):ℝ)*π/12))^(3/2:ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : (j+1:ℝ) ≤ 12 := by exact_mod_cast (show j+1≤12 by have := mem_range.mp hj; omega)
    have hp : 0≤ ((j+1:ℕ):ℝ)*π/12 := by positivity
    apply Real.mul_rpow (by norm_num) (sin_nonneg_of_mem_Icc ⟨hp,?_⟩)
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<12),Nat.cast_add_one]
    linarith only [mul_le_mul_of_nonneg_right hj' pi_pos.le]
  have h : (1251:ℝ)/1250*(6*π) < ∑ j ∈ range 11,term (j+1) := lt_of_lt_of_le
    (by linarith only [Real.pi_lt_d4]) sum_bound
  apply lt_of_lt_of_eq ((lt_div_iff₀ (by positivity : 0<6*π)).mpr h)
  rw [fact]; ring

#print axioms twelve_packet_gap
end GagatsosTwelvePackets
