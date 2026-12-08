import Campaign.GagatsosAngularAmplitude
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact angular control of the vacuum / n-photon interference. -/
noncomputable section
namespace GagatsosAngularAmplitude
open Real Complex MeasureTheory Set

def interference (x : ℝ) := (2*Real.pi)⁻¹ * ∫ t in (0:ℝ)..2*Real.pi, |1+2*x*Real.cos t|
private def cap (x t : ℝ) := max 0 (2*x*Real.cos t-1)
@[fun_prop] private theorem cap_cont (x : ℝ) : Continuous (cap x) := by unfold cap; fun_prop
private def excess (x : ℝ) := (2/Real.pi)*(∫ t in (0:ℝ)..Real.pi/2, cap x t)

private theorem reflect (f : ℝ→ℝ) (hf : Continuous f) (x : ℝ) :
    (∫ t in (0:ℝ)..2*x, f t) = ∫ t in (0:ℝ)..x, (f t+f (2*x-t)) := by
  have V : Continuous (fun t : ℝ => f (2*x-t)) := hf.comp (by fun_prop)
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (V.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left,sub_zero,show 2*x-x=x by ring]
  exact (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

private theorem split_mean (x : ℝ) (hx : 0≤x) : interference x = 1+excess x := by
  let f := fun t => |1+2*x*Real.cos t|
  have cont : Continuous f := by dsimp [f]; fun_prop
  have all : (∫ t in (0:ℝ)..2*Real.pi, f t) = 2*∫ t in (0:ℝ)..Real.pi, f t := by
    rw [reflect f cont Real.pi,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro t _
    dsimp [f]; rw [Real.cos_two_pi_sub]; ring
  have half : (∫ t in (0:ℝ)..Real.pi, f t) =
      Real.pi+2*∫ t in (0:ℝ)..Real.pi/2, cap x t := by
    have re := reflect f cont (Real.pi/2)
    rw [show 2*(Real.pi/2)=Real.pi by ring] at re
    rw [re]
    have g : (∫ t in (0:ℝ)..Real.pi/2, (f t+f (Real.pi-t))) =
        ∫ t in (0:ℝ)..Real.pi/2,(2+2*cap x t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by positivity : 0≤Real.pi/2)] at ht
      have pc := Real.cos_nonneg_of_mem_Icc (show t∈Icc (-(Real.pi/2)) (Real.pi/2) from
        ⟨(by linarith [ht.1,Real.pi_pos]),ht.2⟩)
      have p : 0≤2*x*Real.cos t := by positivity
      dsimp [f,cap]; rw [Real.cos_pi_sub]
      rw [abs_of_nonneg (by linarith : 0≤1+2*x*Real.cos t)]
      rcases le_total (2*x*Real.cos t) 1 with h|h
      · rw [max_eq_left (by linarith),abs_of_nonneg (by linarith only [h])]
        ring
      · rw [max_eq_right (by linarith),abs_of_nonpos (by linarith only [h])]
        ring
    rw [g,intervalIntegral.integral_add intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,smul_eq_mul]; ring
  change (2*Real.pi)⁻¹*(∫ t in (0:ℝ)..2*Real.pi, f t) = 1+excess x
  rw [all,half]; dsimp only [excess]; field_simp

private theorem excess_one : excess 1 = 2*Real.sqrt 3/Real.pi-2/3 := by
  have h₁ : (∫ t in (0:ℝ)..Real.pi/3, cap 1 t) =
      ∫ t in (0:ℝ)..Real.pi/3,(2*Real.cos t-1) := by
    apply intervalIntegral.integral_congr; intro t ht
    rw [uIcc_of_le (by positivity : 0≤Real.pi/3)] at ht
    have e := Real.cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith [Real.pi_pos] : Real.pi/3≤Real.pi) ht.2
    rw [Real.cos_pi_div_three] at e
    dsimp [cap]; rw [mul_one,max_eq_right (by linarith)]
  have h₂ : (∫ t in Real.pi/3..Real.pi/2, cap 1 t) = 0 := by
    calc
      _ = ∫ _t in Real.pi/3..Real.pi/2,(0:ℝ) := ?_
      _ = _ := intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr; intro t ht
    rw [uIcc_of_le (by linarith [Real.pi_pos] : Real.pi/3≤Real.pi/2)] at ht
    have e := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0≤Real.pi/3) (by linarith [ht.2,Real.pi_pos] : t≤Real.pi) ht.1
    rw [Real.cos_pi_div_three] at e
    dsimp [cap]; rw [mul_one,max_eq_left (by linarith)]
  have hf := cap_cont 1
  rw [excess,←intervalIntegral.integral_add_adjacent_intervals (b:=Real.pi/3)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),h₁,h₂,add_zero,intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,integral_cos,Real.sin_pi_div_three,Real.sin_zero,
    intervalIntegral.integral_const,smul_eq_mul]
  field_simp; ring

private theorem excess_small (x : ℝ) (hx : 0≤x) (hq : x≤1) : excess x ≤ x^2*excess 1 := by
  dsimp only [excess]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by positivity) (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro t _
  dsimp [cap]; rw [mul_one]
  apply max_le (mul_nonneg (sq_nonneg _) (le_max_left _ _))
  have e := Real.cos_le_one t
  rcases le_total (2*Real.cos t) 1 with h|h
  · rw [max_eq_left (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left h hx,hq]
  · rw [max_eq_right (by linarith)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (show 0≤1+x-2*x*Real.cos t by
      nlinarith only [mul_le_mul_of_nonneg_left e hx,hq])]

private theorem excess_large (x : ℝ) (hx : 1≤x) : excess x ≤ excess 1+(4/Real.pi)*(x-1) := by
  have e (t : ℝ) (ht : t∈Icc 0 (Real.pi/2)) : cap x t ≤ cap 1 t + (2*(x-1))*Real.cos t := by
    have pc := Real.cos_nonneg_of_mem_Icc (show t∈Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨(by linarith [ht.1,Real.pi_pos]),ht.2⟩)
    dsimp [cap]; rw [mul_one]
    apply max_le (add_nonneg (le_max_left _ _) (by positivity))
    linarith only [le_max_right 0 (2*Real.cos t-1)]
  have integ := intervalIntegral.integral_mono_on (a:=0) (b:=Real.pi/2) (by positivity)
    (show IntervalIntegrable (cap x) volume 0 (Real.pi/2) by apply Continuous.intervalIntegrable; fun_prop)
    (show IntervalIntegrable (fun t => cap 1 t+(2*(x-1))*Real.cos t) volume 0 (Real.pi/2) by
      apply Continuous.intervalIntegrable; fun_prop) e
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul,integral_cos,
    Real.sin_pi_div_two,Real.sin_zero] at integ
  dsimp only [excess]
  have hr := mul_le_mul_of_nonneg_left integ (by positivity : 0≤2/Real.pi)
  convert hr using 1; ring

/-- A strict improvement over the triangle inequality for each angular
mean, uniform in the nonnegative amplitude ratio. -/
theorem interference_excess (x : ℝ) (hx : 0≤x) :
    interference x - 1 ≤ (7/4:ℝ)*(amplitude 1 x-1) := by
  rw [split_mean x hx]; simp only [add_sub_cancel_left]
  have sqrt3 : Real.sqrt 3 < (1733:ℝ)/1000 := by
    apply (Real.sqrt_lt' (by norm_num)).mpr; norm_num
  have hon : excess 1 ≤ 7/16 := by
    rw [excess_one]; apply (sub_le_iff_le_add).mpr
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d2]
  by_cases h : x≤1
  · have h₀ := (excess_small x hx h).trans (mul_le_mul_of_nonneg_left hon (sq_nonneg _))
    linarith only [h₀,small_lower x hx h]
  · have h' : 1≤x := le_of_lt (lt_of_not_ge h)
    have hpi : 4/Real.pi≤21/16 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d2])
    have h₁ := (excess_large x h').trans (add_le_add hon (mul_le_mul_of_nonneg_right hpi (sub_nonneg.mpr h')))
    have lo : (1+3*(x-1))/4 ≤ amplitude 1 x-1 := by
      refine le_trans ?_ (sub_le_sub_right (large_lower x h') _)
      have pos : 0<x := by linarith
      field_simp
      nlinarith only [sq_nonneg (x-1)]
    linarith only [h₁,lo]

#print axioms interference_excess
end GagatsosAngularAmplitude
