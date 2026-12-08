import Campaign.WignerHarmonicConstant
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! All Fourier harmonics of the absolute cosine and their integration against
arbitrary probability laws. The π-periodic absolute sine is used before a
phase shift, so its interval of integration has no interior sign break. -/
noncomputable section
namespace WignerAbsoluteCosine
open AddCircle MeasureTheory Complex Set Filter
open scoped Real Topology ComplexConjugate

private instance : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

private theorem per : Function.Periodic (fun x : ℝ => ((|Real.sin x|:ℝ):ℂ)) Real.pi := by
  intro x
  simp

private def wave : C(AddCircle Real.pi,ℂ) where
  toFun := per.lift
  continuous_toFun := continuous_quot_lift _ (by fun_prop)

private theorem wave_coe (x : ℝ) : wave (x:AddCircle Real.pi) = ((|Real.sin x|:ℝ):ℂ) := rfl

private def coeff (n : ℤ) : ℝ := 2/(Real.pi*(1-4*(n:ℝ)^2))

private lemma denominator (n : ℤ) : 1-4*(n:ℂ)^2≠0 := by
  have h : (1:ℤ)-4*n^2 ≠ 0 := by
    by_cases hn : n=0
    · simp [hn]
    · have hn2 : 0<n^2 := sq_pos_of_ne_zero hn
      omega
  exact_mod_cast h

private theorem sine_integral (n : ℤ) :
    (∫ x in (0:ℝ)..Real.pi, Complex.exp ((-2*(n:ℂ)*I)*x)*(Real.sin x:ℂ)) =
    2/(1-4*(n:ℂ)^2) := by
  let a : ℂ := -2*(n:ℂ)*I
  let D := fun x : ℂ => Complex.exp (a*x)*(a*Complex.sin x-Complex.cos x)
  have ha : a^2 = -4*(n:ℂ)^2 := by
    dsimp [a]; ring_nf; simp [Complex.I_sq]
  have diff (x : ℝ) : HasDerivAt (fun y : ℝ => D y) ((1-4*(n:ℂ)^2)*(Complex.exp (a*x)*(Real.sin x:ℂ))) x := by
    have h := ((((hasDerivAt_id (x:ℂ)).const_mul a).cexp).mul (((Complex.hasDerivAt_sin _).const_mul a).sub (Complex.hasDerivAt_cos _))).comp_ofReal
    convert h using 1
    · rfl
    dsimp only [id_eq,Pi.sub_apply]
    rw [Complex.ofReal_sin]
    linear_combination -(Complex.exp (a*x)*Complex.sin (x:ℂ))*ha
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=Real.pi) (f:=fun y:ℝ=>D y)
    (f':=fun x:ℝ => (1-4*(n:ℂ)^2)*(Complex.exp (a*x)*(Real.sin x:ℂ)))
    (fun x _ => diff x) ((by fun_prop : Continuous (fun x:ℝ => (1-4*(n:ℂ)^2)*(Complex.exp (a*x)*(Real.sin x:ℂ)))).intervalIntegrable ..)
  have ep : Complex.exp (a*Real.pi) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (-n) using 2
    push_cast; ring
  rw [intervalIntegral.integral_const_mul] at e
  simp [D,ep] at e
  apply (eq_div_iff (denominator n)).2
  change (∫ x in (0:ℝ)..Real.pi, Complex.exp (a*x)*(Real.sin x:ℂ))*_ = _
  rw [mul_comm]
  convert e using 1 <;> norm_num

private theorem fourier_coeff (n : ℤ) : fourierCoeff wave n = (coeff n : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0,zero_add]
  have h : (∫ x in (0:ℝ)..Real.pi, @fourier Real.pi (-n) x • wave x) =
      ∫ x in (0:ℝ)..Real.pi, Complex.exp ((-2*(n:ℂ)*I)*x)*(Real.sin x:ℂ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le Real.pi_pos.le] at hx
    change fourier (-n) (x:AddCircle Real.pi) • wave (x:AddCircle Real.pi) = _
    rw [wave_coe,abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hx),fourier_coe_apply,smul_eq_mul]
    congr 2
    push_cast; field_simp
  rw [h,sine_integral]
  simp only [Complex.real_smul, coeff]
  push_cast
  field_simp [denominator n]

private lemma abs_coeff (n : ℤ) (hn : n≠0) : |coeff n| = (2/Real.pi)/(4*(n:ℝ)^2-1) := by
  have hZ : 1≤n^2 := by have t := sq_pos_of_ne_zero hn; omega
  have hR : 1≤(n:ℝ)^2 := by exact_mod_cast hZ
  have hpos : 0<4*(n:ℝ)^2-1 := by linarith
  rw [coeff,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos Real.pi_pos,
    abs_of_neg (by linarith : 1-4*(n:ℝ)^2<0)]
  rw [show -(1-4*(n:ℝ)^2)=4*(n:ℝ)^2-1 by ring]
  field_simp

private theorem sum_coeff : Summable coeff := by
  apply Summable.of_norm_bounded_eventually ((Real.summable_one_div_int_pow.mpr (by decide : 1<2)).mul_left (2/Real.pi))
  filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with n hn
  rw [Real.norm_eq_abs,abs_coeff n hn, mul_one_div]
  have hZ : 1≤n^2 := by have t := sq_pos_of_ne_zero hn; omega
  have hR : 1≤(n:ℝ)^2 := by exact_mod_cast hZ
  gcongr; linarith

private def term (x : ℝ) (j : ℤ) : ℝ := coeff j*Real.cos (2*(j:ℝ)*x)

private theorem sin_series (x : ℝ) :
    |Real.sin x| = 2/Real.pi + 2*∑' n : ℕ, term x ((n:ℤ)+1) := by
  have hcoef : Summable (fourierCoeff wave) := by
    exact (Complex.summable_ofReal.mpr sum_coeff).congr fun n => (fourier_coeff n).symm
  have h := Complex.hasSum_re (has_pointwise_sum_fourier_series_of_summable hcoef (x:AddCircle Real.pi))
  have ht : HasSum (term x) |Real.sin x| := by
    rw [wave_coe,Complex.ofReal_re] at h
    apply h.congr_fun
    intro j
    rw [fourier_coeff,fourier_coe_apply,smul_eq_mul,Complex.re_ofReal_mul]
    have phase : 2*(Real.pi:ℂ)*I*j*x/Real.pi = ((2*(j:ℝ)*x:ℝ):ℂ)*I := by push_cast; field_simp
    rw [phase,Complex.exp_ofReal_mul_I_re]
    rfl
  have even : Function.Even (term x) := by
    intro j
    simp only [term,coeff,Int.cast_neg,neg_sq]
    rw [show 2*(-(j:ℝ))*x=-(2*j*x) by ring,Real.cos_neg]
  have eq := (tsum_int_eq_zero_add_two_mul_tsum_pnat even ht.summable).symm.trans ht.tsum_eq
  rw [tsum_pnat_eq_tsum_succ (f:=fun n : ℕ => term x n)] at eq
  simpa [term,coeff,two_nsmul,two_mul] using eq.symm

/-- Half of the cosine coefficient at the positive even frequency 2(n+1). -/
def amplitude (n : ℕ) : ℝ := coeff ((n:ℤ)+1)*(-1)^(n+1)

private theorem amplitude_abs (n : ℕ) : |amplitude n|=(2/Real.pi)/(4*((n:ℝ)+1)^2-1) := by
  rw [amplitude,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_coeff _ (by omega)]
  push_cast
  rfl

private theorem amplitude_summable : Summable (fun n : ℕ => |amplitude n|) := by
  have h := sum_coeff.abs.comp_injective (i:=fun n : ℕ => (n:ℤ)+1) (by intro a b e; change (a:ℤ)+1=(b:ℤ)+1 at e; omega)
  apply h.congr
  intro n
  simp [amplitude,abs_mul,abs_pow]

/-- Fourier series of the absolute cosine at every real argument. -/
theorem abs_cos_series (x : ℝ) : |Real.cos x| = 2/Real.pi +
    2*∑' n : ℕ, amplitude n*Real.cos (2*((n:ℝ)+1)*x) := by
  rw [← Real.sin_add_pi_div_two, sin_series]
  congr 2
  apply tsum_congr
  intro n
  unfold term amplitude
  push_cast
  rw [show 2*((n:ℝ)+1)*(x+Real.pi/2)=2*((n:ℝ)+1)*x+(n+1:ℕ)*Real.pi by push_cast; ring,
    Real.cos_add_nat_mul_pi]
  ring

/-- Absolute cosine averaged against a nonnegative integrable weight. All
moments and the conclusion use the original measure, with no normalization. -/
theorem weighted_abs_cos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w θ : Ω → ℝ) (hw : Integrable w μ) (nw : ∀ ω, 0≤w ω) (hθ : AEMeasurable θ μ) (D : ℝ)
    (H : ∀ n : ℕ, |∫ ω, w ω*Real.cos (2*((n:ℝ)+1)*θ ω) ∂μ| ≤ D/((n:ℝ)+1)) :
    (∫ ω, w ω*|Real.cos (θ ω)| ∂μ) ≤ (2/Real.pi)*(∫ ω, w ω ∂μ) + (4/Real.pi)*D*(2*Real.log 2-1) := by
  let G := fun n : ℕ => fun ω : Ω => amplitude n * (w ω*Real.cos (2*((n:ℝ)+1)*θ ω))
  have bound (n : ℕ) (ω : Ω) : ‖G n ω‖ ≤ |amplitude n| * w ω := by
    change |amplitude n * (w ω * _)| ≤ _
    rw [abs_mul,abs_mul,abs_of_nonneg (nw ω)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (nw ω) (Real.abs_cos_le_one _)) (abs_nonneg _)
  have hG (n : ℕ) : Integrable (G n) μ :=
    (hw.const_mul |amplitude n|).mono' (by unfold G; fun_prop (disch := aesop)) (ae_of_all _ (bound n))
  have hsg : Summable (fun n : ℕ => ∫ ω, ‖G n ω‖ ∂μ) := by
    apply Summable.of_norm_bounded (amplitude_summable.mul_right (∫ ω, w ω ∂μ))
    intro n
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [integral_const_mul] using integral_mono (hG n).norm (hw.const_mul _) (bound n)
  have hcos : Integrable (fun ω => w ω*|Real.cos (θ ω)|) μ := by
    apply hw.mono' (by fun_prop (disch := aesop))
    filter_upwards with ω
    simp only [Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (nw ω)]
    exact mul_le_of_le_one_right (nw ω) (Real.abs_cos_le_one _)
  have e (ω : Ω) : (∑' n, G n ω) = (w ω*|Real.cos (θ ω)|-(2/Real.pi)*w ω)/2 := by
    have h := abs_cos_series (θ ω)
    calc
      _ = w ω * ∑' n, amplitude n*Real.cos (2*((n:ℝ)+1)*θ ω) := by
        rw [←tsum_mul_left]; apply tsum_congr; intro n; unfold G; ring
      _ = _ := by rw [h]; ring
  have sum := integral_tsum_of_summable_integral_norm hG hsg
  simp_rw [e] at sum
  rw [integral_div,integral_sub hcos (hw.const_mul _),integral_const_mul] at sum
  have Hk (n : ℕ) : (∫ ω, G n ω ∂μ) ≤ ((2/Real.pi)*D)*(1/(((n:ℝ)+1)*(4*((n:ℝ)+1)^2-1))) := by
    change (∫ ω, amplitude n*(w ω*Real.cos (2*((n:ℝ)+1)*θ ω)) ∂μ) ≤ _
    rw [integral_const_mul]
    calc
      _ ≤ |amplitude n| * |∫ ω, w ω*Real.cos (2*((n:ℝ)+1)*θ ω) ∂μ| := by rw [←abs_mul]; exact le_abs_self _
      _ ≤ |amplitude n| * (D/((n:ℝ)+1)) := mul_le_mul_of_nonneg_left (H n) (abs_nonneg _)
      _ = _ := by rw [amplitude_abs]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have major := WignerHarmonicConstant.coefficient_sum.mul_left ((2/Real.pi)*D)
  have hsum := (hasSum_integral_of_summable_integral_norm hG hsg).summable.tsum_le_tsum Hk major.summable
  rw [major.tsum_eq,sum] at hsum
  calc
    _ ≤ (2/Real.pi)*(∫ ω, w ω ∂μ) + 2*((2/Real.pi)*D*(2*Real.log 2-1)) := by linarith only [hsum]
    _ = _ := by ring

theorem expected_abs_cos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (θ : Ω → ℝ) (hθ : Measurable θ) (D : ℝ)
    (H : ∀ n : ℕ, |∫ ω, Real.cos (2*((n:ℝ)+1)*θ ω) ∂μ| ≤ D/((n:ℝ)+1)) :
    (∫ ω, |Real.cos (θ ω)| ∂μ) ≤ 2/Real.pi + (4/Real.pi)*D*(2*Real.log 2-1) := by
  simpa using weighted_abs_cos μ (fun _ => 1) θ (integrable_const _) (fun _ => zero_le_one)
    hθ.aemeasurable D (by simpa using H)

end WignerAbsoluteCosine
