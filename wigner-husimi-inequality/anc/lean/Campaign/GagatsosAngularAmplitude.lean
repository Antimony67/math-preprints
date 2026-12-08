import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lower bounds for the genuine angular average of a coherent two-term
amplitude. A modulus-one rational test on the circle gives a first-order
Fourier coefficient without requiring a square-root power series at the boundary. -/
noncomputable section
namespace GagatsosAngularAmplitude
open Real Complex Set Metric MeasureTheory

def amplitude (a b : ℝ) := Real.circleAverage (fun z : ℂ => ‖(a:ℂ)+b*z‖) 0 1

theorem amplitude_swap (a b : ℝ) : amplitude a b = amplitude b a := by
  unfold amplitude
  rw [←circleAverage_zero_one_congr_inv (f:=fun z : ℂ => ‖(b:ℂ)+a*z‖)]
  apply circleAverage_congr_sphere
  intro z hz
  have nz : ‖z‖=1 := by simpa [mem_sphere] using hz
  have zne : z≠0 := norm_ne_zero_iff.mp (by rw [nz]; norm_num)
  dsimp only
  rw [show (a:ℂ)+b*z=z*(b+(a:ℂ)*z⁻¹) by field_simp; ring,norm_mul,nz,one_mul]

theorem rational_test (a b t : ℝ) (h0 : 0≤t) (ht : t<1) :
    a+b*t-a*t^2 ≤ amplitude a b := by
  let N (z : ℂ) := (a:ℂ)+b*t-(a:ℂ)*t^2+b*z
  let D (z : ℂ) := 1+(t:ℂ)*z
  let L (z : ℂ) := N z / D z
  let T (z : ℂ) := (a:ℂ)*t*z⁻¹+L z
  have nozero (z : ℂ) (h : ‖z‖≤1) : D z≠0 := by
    intro e
    have ee : (t:ℂ)*z = -1 := by dsimp [D] at e; linear_combination e
    have := congrArg norm ee
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0,norm_neg,norm_one] at this
    nlinarith only [mul_le_mul_of_nonneg_left h h0,ht,this]
  have d : DiffContOnCl ℂ L (ball 0 |(1:ℝ)|) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have h : ‖z‖ ≤ 1 := by
      simpa [mem_closedBall] using (closure_ball_subset_closedBall hz)
    exact (((show Differentiable ℂ N by dsimp [N]; fun_prop) z).div
      ((show Differentiable ℂ D by dsimp [D]; fun_prop) z) (nozero z h)).differentiableWithinAt
  have iL : CircleIntegrable L 0 1 := by
    apply ContinuousOn.circleIntegrable (by norm_num)
    apply (show Continuous N by dsimp [N]; fun_prop).continuousOn.div (show ContinuousOn D _ by dsimp [D]; fun_prop)
    intro z hz; exact nozero z (by simpa [mem_sphere] using (mem_sphere.mp hz).le)
  have iT : CircleIntegrable (fun z : ℂ => (a:ℂ)*t*z⁻¹) 0 1 := by
    apply ContinuousOn.circleIntegrable (by norm_num)
    apply continuousOn_const.mul (continuousOn_id.inv₀ _)
    intro z hz
    have n : ‖z‖=1 := by simpa [mem_sphere] using hz
    exact norm_ne_zero_iff.mp (by change ‖z‖≠0; rw [n]; norm_num)
  have zero : circleAverage (fun z : ℂ => (a:ℂ)*t*z⁻¹) 0 1 = 0 := by
    rw [circleAverage_zero_one_congr_inv (f:=fun z : ℂ => (a:ℂ)*t*z)]
    simpa using ((show Differentiable ℂ (fun z : ℂ => (a:ℂ)*t*z) by fun_prop).diffContOnCl
      (s:=ball 0 |(1:ℝ)|)).circleAverage
  have avg : circleAverage T 0 1 = Complex.ofReal (a+b*t-a*t^2) := by
    rw [show T = (fun z : ℂ => (a:ℂ)*t*z⁻¹)+L from rfl,circleAverage_add iT iL,zero,d.circleAverage]
    simp [L,N,D]
  have eq : circleAverage (fun z => ‖T z‖) 0 1 = amplitude a b := by
    apply circleAverage_congr_sphere
    intro z hz
    have nz : ‖z‖=1 := by simpa [mem_sphere] using hz
    have zne : z≠0 := norm_ne_zero_iff.mp (by rw [nz]; norm_num)
    have e : T z = ((a:ℂ)+b*z)*(z+t)/(z*D z) := by
      dsimp only [T,L,N]; field_simp [nozero z nz.le,zne]; dsimp [D]; ring
    dsimp only
    rw [e,norm_div,norm_mul,norm_mul,nz,one_mul]
    have ne : ‖z+t‖=‖D z‖ := by
      have prod : z*(star (D z))=z+(t:ℂ) := by
        have unit := Complex.mul_conj' z
        rw [nz] at unit
        simp only [D,star_add,star_mul',star_one,Complex.star_def,Complex.conj_ofReal]
        norm_num at unit
        linear_combination (t:ℂ)*unit
      rw [←prod,norm_mul,norm_star,nz,one_mul]
    rw [ne,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (nozero z nz.le))]
  have upper := norm_circleAverage_le_circleAverage_norm (f:=T) (c:=0) (R:=1)
  rw [avg,eq,Complex.norm_real,Real.norm_eq_abs] at upper
  exact (le_abs_self _).trans upper



/-- Two lower supports for the full unit-circle mean. -/
theorem small_lower (x : ℝ) (hx : 0≤x) (hx1 : x≤1) :
    1+x^2/4 ≤ amplitude 1 x := by
  have h := rational_test 1 x (x/2) (by positivity) (by linarith)
  linarith only [h]

theorem large_lower (x : ℝ) (hx : 1≤x) :
    x+1/(4*x) ≤ amplitude 1 x := by
  rw [amplitude_swap]
  have xp : 0<x := by linarith
  have h := rational_test x 1 (1/(2*x)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
  have e : x+1*(1/(2*x))-x*(1/(2*x))^2=x+1/(4*x) := by field_simp; ring
  simpa only [e] using h

/-- A global hyperbolic lower support for use in Jensen's inequality. -/
theorem hyperbolic_lower (x : ℝ) (hx : 0≤x) :
    Real.sqrt (4+x^2) - 2 ≤ amplitude 1 x - 1 := by
  have bound : Real.sqrt (4+x^2) ≤ amplitude 1 x+1 := by
    by_cases h : x≤1
    · have b := small_lower x hx h
      apply Real.sqrt_le_iff.mpr
      constructor
      · nlinarith [sq_nonneg x]
      · nlinarith only [sq_nonneg (x^2),mul_self_le_mul_self (by positivity : (0:ℝ)≤2+x^2/4)
          (by linarith only [b] : 2+x^2/4 ≤ amplitude 1 x+1)]
    · have hx' : 1≤x := le_of_lt (lt_of_not_ge h)
      have xp : 0<x := by linarith
      have b := large_lower x hx'
      have scalar : 4+x^2 ≤ (x+1/(4*x)+1)^2 := by
        rw [←sub_nonneg]
        field_simp
        obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx'
        ring_nf
        positivity
      exact (Real.sqrt_le_iff.mpr ⟨by positivity,scalar⟩).trans (by linarith)
  linarith

#print axioms rational_test
#print axioms hyperbolic_lower
end GagatsosAngularAmplitude
