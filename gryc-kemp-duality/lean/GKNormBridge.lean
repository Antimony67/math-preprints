import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Converting an exact fourth-power certificate for the Segal–Bargmann
pairing to the claimed norm bound, with its original radical constant. -/
noncomputable section
namespace GKNormBridge

/-- Gryc–Kemp's C_p at p=4/3 and conjugate exponent q=4. -/
def fourThirdsConstant : ℝ :=
  2 / ((4/3:ℝ)^(3/4:ℝ) * (4:ℝ)^(1/4:ℝ))

private theorem three_quarters_fourth (x : ℝ) (hx : 0 ≤ x) :
    (x^(3/4:ℝ))^4 = x^3 := by
  calc
    _ = x ^ ((3/4:ℝ)*(4:ℕ)) := (Real.rpow_mul_natCast hx _ 4).symm
    _ = x ^ (3:ℝ) := by norm_num
    _ = x ^ 3 := Real.rpow_natCast x 3

private theorem one_quarter_fourth (x : ℝ) (hx : 0 ≤ x) :
    (x^(1/4:ℝ))^4 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem one_half_fourth (x : ℝ) (hx : 0 ≤ x) :
    (x^(1/2:ℝ))^4 = x^2 := by
  calc
    _ = x ^ ((1/2:ℝ)*(4:ℕ)) := (Real.rpow_mul_natCast hx _ 4).symm
    _ = x ^ (2:ℝ) := by norm_num
    _ = x ^ 2 := Real.rpow_natCast x 2

theorem constant_fourth : fourThirdsConstant^4 = (27/16:ℝ) := by
  unfold fourThirdsConstant
  rw [div_pow, mul_pow, three_quarters_fourth _ (by norm_num),
    one_quarter_fourth _ (by norm_num)]
  norm_num

theorem constant_square_lt : fourThirdsConstant^2 < (13/10:ℝ) := by
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  calc
    (fourThirdsConstant^2)^2 = fourThirdsConstant^4 := by ring
    _ = 27/16 := constant_fourth
    _ < (13/10:ℝ)^2 := by norm_num

/-- u is the absolute pairing; v and w are respectively the 4/3 and the
fourth powers of the two original Gaussian norms. -/
theorem strict_norm (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 < v) (hw : 0 < w)
    (gap : (13/10:ℝ)*v^3*w < u^4) :
    fourThirdsConstant^(1/2:ℝ) * v^(3/4:ℝ) * w^(1/4:ℝ) < u := by
  have hc : 0 ≤ fourThirdsConstant := by unfold fourThirdsConstant; positivity
  apply lt_of_pow_lt_pow_left₀ 4 hu
  calc
    (fourThirdsConstant^(1/2:ℝ) * v^(3/4:ℝ) * w^(1/4:ℝ))^4
        = fourThirdsConstant^2 * v^3 * w := by
            simp only [mul_pow, one_half_fourth _ hc, three_quarters_fourth _ hv.le,
              one_quarter_fourth _ hw.le]
    _ < (13/10:ℝ)*v^3*w :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right constant_square_lt (pow_pos hv 3)) hw
    _ < u^4 := gap

theorem strict_norm_sqrt (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 < v) (hw : 0 < w)
    (gap : (13/10:ℝ)*v^3*w < u^4) :
    Real.sqrt fourThirdsConstant * v^(3/4:ℝ) * w^(1/4:ℝ) < u := by
  simpa only [Real.sqrt_eq_rpow] using strict_norm u v w hu hv hw gap

/-- This formulation permits taking the underlying types to be subtypes of
admissible holomorphic functions or the spaces of all finite polynomials. -/
def classicalBound {X Y : Type*} (pairing : X → Y → ℝ)
    (powerP : X → ℝ) (powerQ : Y → ℝ) : Prop :=
  ∀ x y, pairing x y ≤ Real.sqrt fourThirdsConstant *
    (powerP x)^(3/4:ℝ) * (powerQ y)^(1/4:ℝ)

theorem not_classicalBound {X Y : Type*} (pairing : X → Y → ℝ)
    (powerP : X → ℝ) (powerQ : Y → ℝ) (x : X) (y : Y)
    (hu : 0 ≤ pairing x y) (hv : 0 < powerP x) (hw : 0 < powerQ y)
    (gap : (13/10:ℝ)*(powerP x)^3*(powerQ y) < (pairing x y)^4) :
    ¬ classicalBound pairing powerP powerQ := by
  intro claim
  exact (not_le_of_gt (strict_norm_sqrt _ _ _ hu hv hw gap)) (claim x y)

end GKNormBridge
