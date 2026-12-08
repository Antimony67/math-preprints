import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform lower bound for the absolute oscillation in the interference
of two reciprocal-width Gaussian wave packets. All integrals are Lebesgue
integrals on the actual phase variables. -/
noncomputable section
namespace GagatsosGaussianOscillation
open MeasureTheory Real
open scoped ComplexConjugate

abbrev P := ℝ × ℝ
def weight (a : ℝ) (z : P) := Real.exp (-a*(z.1^2+z.2^2))
def phase (b : ℝ) (z : P) := b*z.1*z.2
def oscillatory (a b : ℝ) (z : P) : ℂ :=
  (weight a z : ℂ)*Complex.exp (((phase b z : ℝ):ℂ)*Complex.I)

theorem weight_int (a : ℝ) (ha : 0<a) : Integrable (weight a) := by
  have h := (integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq ha)
  apply h.congr
  filter_upwards with z
  change Real.exp (-a*z.1^2)*Real.exp (-a*z.2^2) = _
  rw [←Real.exp_add]
  unfold weight
  congr 1
  ring

theorem osc_int (a b : ℝ) (ha : 0<a) : Integrable (oscillatory a b) := by
  apply (weight_int a ha).mono' (show Continuous (oscillatory a b) by unfold oscillatory weight phase; fun_prop).aestronglyMeasurable
  filter_upwards with z
  rw [oscillatory,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<weight a z from Real.exp_pos _)]

private theorem gaussian_phase (a b : ℝ) (ha : 0<a) :
    (∫ p : ℝ, (Real.exp (-a*p^2):ℂ)*Complex.exp (((b*p:ℝ):ℂ)*Complex.I)) =
      ((Real.sqrt (Real.pi/a)*Real.exp (-b^2/(4*a)):ℝ):ℂ) := by
  have h := fourierIntegral_gaussian (b:=(a:ℂ)) (by simpa using ha) (b:ℂ)
  have base := integral_gaussian_complex (b:=(a:ℂ)) (by simpa using ha)
  have eq : (∫ x : ℝ, Complex.exp (-(a:ℂ)*(x:ℂ)^2)) = (Real.sqrt (Real.pi/a) : ℂ) := by
    rw [←integral_gaussian a,←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with x
    simp
  rw [←base,eq] at h
  convert h using 1
  · apply integral_congr_ae
    filter_upwards with x
    push_cast
    rw [mul_comm]
    congr 2
    ring
  · push_cast
    ring

def charMass (a b : ℝ) := Real.sqrt (Real.pi/a)*Real.sqrt (Real.pi/(a+b^2/(4*a)))

theorem oscillator_mass (a b : ℝ) (ha : 0<a) :
    (∫ z : P, oscillatory a b z)=(charMass a b:ℂ) := by
  change (∫ z : P, oscillatory a b z ∂volume.prod volume)=_
  rw [integral_prod _ (osc_int a b ha)]
  have section_eq (q : ℝ) : (∫ p : ℝ, oscillatory a b (q,p)) =
      (((Real.sqrt (Real.pi/a))*Real.exp (-(a+b^2/(4*a))*q^2):ℝ):ℂ) := by
    have e (p : ℝ) : oscillatory a b (q,p) =
        (Real.exp (-a*q^2):ℂ)*((Real.exp (-a*p^2):ℂ)*Complex.exp ((((b*q)*p:ℝ):ℂ)*Complex.I)) := by
      unfold oscillatory weight phase
      rw [←mul_assoc,←Complex.ofReal_mul,←Real.exp_add]
      congr 3
      ring
    simp_rw [e]
    rw [integral_const_mul,gaussian_phase a (b*q) ha,←Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [mul_left_comm,←Real.exp_add]
    congr 2
    ring
  simp_rw [section_eq]
  rw [integral_complex_ofReal,integral_const_mul,integral_gaussian]
  rfl

def weights (d : ℕ) (a : ℝ) (z : Fin d → P) := ∏ i, weight a (z i)
def angles (d : ℕ) (b : ℝ) (z : Fin d → P) := ∑ i, phase b (z i)

theorem weights_int (d : ℕ) (a : ℝ) (ha : 0<a) : Integrable (weights d a) :=
  Integrable.fintype_prod (fun _ : Fin d => weight_int a ha)

theorem cos_mass (d : ℕ) (a b k : ℝ) (ha : 0<a) :
    (∫ z, weights d a z*Real.cos (k*angles d b z)) = (charMass a (k*b))^d := by
  have I := integral_fintype_prod_volume_eq_pow (ι:=Fin d) (oscillatory a (k*b))
  rw [oscillator_mass a (k*b) ha,Fintype.card_fin] at I
  have hi : Integrable (fun z : Fin d → P => ∏ i, oscillatory a (k*b) (z i)) :=
    Integrable.fintype_prod (fun _ => osc_int a (k*b) ha)
  have eq (z : Fin d → P) : ∏ i, oscillatory a (k*b) (z i) =
      (weights d a z:ℂ)*Complex.exp ((((k*angles d b z):ℝ):ℂ)*Complex.I) := by
    simp only [oscillatory,Finset.prod_mul_distrib,←Complex.ofReal_prod,←Complex.exp_sum,weights,angles]
    congr 2
    rw [←Finset.sum_mul,←Complex.ofReal_sum,Finset.mul_sum]
    congr 1
    apply congrArg Complex.ofReal
    apply Finset.sum_congr rfl
    intro i _
    unfold phase
    ring
  have re := congrArg Complex.re I
  calc
    _ = ∫ z : Fin d → P, (∏ i, oscillatory a (k*b) (z i)).re := by
      simp_rw [eq,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
    _ = (∫ z : Fin d → P, ∏ i, oscillatory a (k*b) (z i)).re := integral_re hi
    _ = _ := by simpa only [←Complex.ofReal_pow,Complex.ofReal_re] using re

private theorem minorant (t : ℝ) :
    (9+8*Real.cos (2*t)-Real.cos (4*t))/16 ≤ |Real.cos t| := by
  rw [show 4*t=2*(2*t) by ring,Real.cos_two_mul (2*t),Real.cos_two_mul t]
  have h := abs_nonneg (Real.cos t)
  have p := mul_nonneg (mul_nonneg h (sq_nonneg (1-|Real.cos t|))) (show 0≤|Real.cos t|+2 by positivity)
  have e := sq_abs (Real.cos t)
  nlinarith only [p,e,congrArg (fun z : ℝ => z^2) e]

/-- Integrated modulus is at least 9/16 of the Gaussian mass, uniformly
in the frequency. This elementary minorant is sufficient at width 8. -/
theorem absolute_cos (d : ℕ) (a b : ℝ) (ha : 0<a) :
    (9/16:ℝ)*(∫ z, weights d a z) ≤ ∫ z, weights d a z*|Real.cos (angles d b z)| := by
  let g := weights d a
  have gi : Integrable g := weights_int d a ha
  have gp (z) : 0≤g z := Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)
  let C := fun k : ℝ => fun z => g z*Real.cos (k*angles d b z)
  have ci (k : ℝ) : Integrable (C k) := by
    apply gi.mono' (gi.aestronglyMeasurable.mul (show Continuous (fun z => Real.cos (k*angles d b z)) by
      unfold angles phase; fun_prop).aestronglyMeasurable)
    filter_upwards with z
    change |g z*Real.cos (k*angles d b z)| ≤ g z
    rw [abs_mul,abs_of_nonneg (gp z)]
    exact mul_le_of_le_one_right (gp z) (Real.abs_cos_le_one _)
  have interp (z) : (9/16)*g z+(1/2)*C 2 z-(1/16)*C 4 z ≤ |C 1 z| := by
    have t := mul_le_mul_of_nonneg_left (minorant (angles d b z)) (gp z)
    simp only [C,one_mul,abs_mul,abs_of_nonneg (gp z)]
    linarith only [t]
  have ineq := integral_mono (((gi.const_mul (9/16)).add ((ci 2).const_mul (1/2))).sub ((ci 4).const_mul (1/16)))
    (ci 1).abs interp
  simp only [Pi.sub_apply,Pi.add_apply] at ineq
  rw [integral_sub,integral_add] at ineq
  · simp only [integral_const_mul] at ineq
    have hcmp : charMass a (4*b) ≤ charMass a (2*b) := by
      unfold charMass
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply Real.sqrt_le_sqrt
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      apply add_le_add_right
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg b]
    have cmp := pow_le_pow_left₀ (by dsimp [charMass]; positivity : 0≤charMass a (4*b)) hcmp d
    have non : 0≤(charMass a (2*b))^d := by dsimp [charMass]; positivity
    have e (z) : |C 1 z|=g z*|Real.cos (angles d b z)| := by simp [C,abs_of_nonneg (gp z)]
    have m (k) : (∫ z, C k z)=(charMass a (k*b))^d := cos_mass d a b k ha
    simp_rw [e,m] at ineq
    linarith only [ineq,cmp,non]
  · exact gi.const_mul _
  · exact (ci 2).const_mul _
  · exact (gi.const_mul _).add ((ci 2).const_mul _)
  · exact (ci 4).const_mul _

#print axioms absolute_cos
end GagatsosGaussianOscillation
