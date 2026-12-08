import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The analytic inputs for the two exponent ranges
are derived in Campaign/GrycKempAllExponents.md. This file proves the scalar
comparisons to the binary entropy and the rational margin at p = 4/3. -/

namespace ThetaDualConstants

noncomputable def entropy (s : ℝ) : ℝ :=
  ((1+s) * Real.log (1+s) + (1-s) * Real.log (1-s)) / 2

private theorem log_tangent (x a : ℝ) (hx : 0 < x) (ha : 0 < a) :
    x * Real.log a - x * Real.log x ≤ a-x := by
  calc
    x * Real.log a - x * Real.log x = x * Real.log (a/x) := by
      rw [Real.log_div ha.ne' hx.ne']
      ring
    _ ≤ x * (a/x-1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha hx)) hx.le
    _ = a-x := by field_simp [hx.ne'] <;> ring

private theorem entropy_tangent (s a b : ℝ) (hs : 0 ≤ s) (hs' : s < 1)
    (ha : 0 < a) (hb : 0 < b) :
    (1+s) * Real.log a + (1-s) * Real.log b + (2-a-b) ≤ 2 * entropy s := by
  have h₁ := log_tangent (1+s) a (by linarith) ha
  have h₂ := log_tangent (1-s) b (by linarith) hb
  unfold entropy
  linarith

theorem entropy_ge_half_sq (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    s^2/2 ≤ entropy s := by
  have h := entropy_tangent s (Real.exp (s - s^2/2)) (Real.exp (-s - s^2/2))
    hs hs' (Real.exp_pos _) (Real.exp_pos _)
  rw [Real.log_exp, Real.log_exp] at h
  have hsum : Real.exp (s - s^2/2) + Real.exp (-s - s^2/2) ≤ 2 := by
    rw [Real.exp_sub, Real.exp_sub, ← add_div]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    have hc := Real.cosh_le_exp_half_sq s
    rw [Real.cosh_eq] at hc
    linarith
  nlinarith

/-- The small-s Taylor estimate is strictly below the binary entropy functional. -/
theorem central_range (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1/2) :
    (1/5:ℝ) * s^2/2 *
      (1+s+(17/10:ℝ)^(s/(1-s))/(1-s)) < entropy s := by
  have hd : 0 < 1-s := by linarith
  have ht : s/(1-s) ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  have hp : (17/10:ℝ)^(s/(1-s)) ≤ 17/10 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 17/10 by norm_num) ht)
  have hq : (17/10:ℝ)^(s/(1-s))/(1-s) ≤ 17/5 :=
    (div_le_iff₀ hd).2 (by linarith)
  have hcoeff : 1+s+(17/10:ℝ)^(s/(1-s))/(1-s) ≤ 49/10 := by linarith
  have hbound := mul_le_mul_of_nonneg_left hcoeff
    (show 0 ≤ (1/5:ℝ)*s^2/2 by positivity)
  have he := entropy_ge_half_sq s hs.le (by linarith)
  nlinarith [sq_pos_of_pos hs]

/-- The fourth-moment and supremum interpolation estimate in the outer range. -/
theorem outer_range (s : ℝ) (hs : (1/2:ℝ) ≤ s) (hs' : s < 1) :
    (2*s-1) * Real.log (17/10) + (1-s) * Real.log (6/5) < entropy s := by
  let m : ℝ := 17/10
  let b : ℝ := 6/5
  have hm : 0 < m := by norm_num [m]
  have hb : 0 < b := by norm_num [b]
  have h := entropy_tangent s m (b^2/m^3) (by linarith) hs' hm (by positivity)
  have hgap : 0 < 2-m-b^2/m^3 := by norm_num [m,b]
  rw [Real.log_div (pow_ne_zero _ hb.ne') (pow_ne_zero _ hm.ne'),
    Real.log_pow, Real.log_pow] at h
  change (2*s-1)*Real.log m + (1-s)*Real.log b < entropy s
  push_cast at h
  nlinarith

theorem fourth_moment_margin : 64 * 51^8 < 75 * 50^8 := by norm_num

theorem relative_margin_at_four_thirds :
    (51/50:ℝ)^8 < ((27/16:ℝ)/(6/5:ℝ)^2) := by norm_num

#print axioms central_range
#print axioms outer_range
#print axioms relative_margin_at_four_thirds
end ThetaDualConstants
