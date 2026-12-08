import Campaign.WignerComplexGaussianMoments
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space

/-! Planar standard complex Gaussian moments for the vacuum--k-photon amplitudes. -/
noncomputable section
namespace GagatsosFockGaussianMoments
open MeasureTheory Complex Finset
open scoped ComplexConjugate ENNReal

def gauss : Measure ℂ := volume.withDensity (fun z:ℂ=>ENNReal.ofReal (Real.exp (-‖z‖^2)/Real.pi))

private theorem weighted (m n:ℕ) (z:ℂ) :
    (ENNReal.ofReal (Real.exp (-‖z‖^2)/Real.pi)).toReal • (z^m*(star z)^n) =
      (Real.pi:ℂ)⁻¹*((Real.exp (-‖z‖^2):ℂ)*z^m*(star z)^n) := by
  rw [ENNReal.toReal_ofReal (by positivity),Complex.real_smul,Complex.ofReal_div]
  ring

theorem mixed_integrable (m n:ℕ) : Integrable (fun z:ℂ=> z^m*(star z)^n) gauss := by
  unfold gauss
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [weighted]
  exact (WignerComplexGaussianMoments.integrable_mixed_moment m n).const_mul _

theorem mixed (m n:ℕ) : (∫z:ℂ,z^m*(star z)^n ∂gauss)= if m=n then (m.factorial:ℂ) else 0 := by
  unfold gauss
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [weighted,integral_const_mul,WignerComplexGaussianMoments.mixed_moment]
  split <;> simp [Real.pi_ne_zero]

instance : IsProbabilityMeasure gauss := by
  have i : Integrable (fun _:ℂ => (1:ℂ)) gauss := by simpa using mixed_integrable 0 0
  have : IsFiniteMeasure gauss := (integrable_const_iff (μ:=gauss) (c:=(1:ℂ))).1 i |>.resolve_left one_ne_zero
  have h := mixed 0 0
  simp only [pow_zero,mul_one,ite_true,Nat.factorial_zero,Nat.cast_one,integral_const] at h
  have rr := congrArg norm h
  simp only [norm_smul,norm_one,mul_one,Real.norm_of_nonneg measureReal_nonneg] at rr
  exact ⟨by rw [←ENNReal.ofReal_toReal (measure_ne_top gauss Set.univ),←measureReal_def,rr]; simp⟩

private theorem same (m:ℕ) (z:ℂ) : z^m*(star z)^m=((‖z‖^(2*m):ℝ):ℂ) := by
  rw [←mul_pow,Complex.star_def,Complex.mul_conj',←Complex.ofReal_pow]
  norm_cast; rw [pow_mul]

theorem radial (m:ℕ) : (∫z:ℂ, ‖z‖^(2*m) ∂gauss)= m.factorial := by
  apply Complex.ofReal_injective
  have h:=mixed m m
  simpa only [same,integral_complex_ofReal,ite_true,Complex.ofReal_natCast] using h

def xi (k:ℕ) (z:ℂ) : ℂ := ((Real.sqrt 2:ℂ)*z)^k/((Real.sqrt k.factorial:ℝ):ℂ)
private def amp (k:ℕ) : ℝ := (Real.sqrt 2)^k / Real.sqrt k.factorial
private theorem xi_eq (k:ℕ) (z:ℂ) : xi k z = (amp k:ℂ)*z^k := by
  simp only [xi,amp,mul_pow,Complex.ofReal_div,Complex.ofReal_pow]; ring

private theorem amp_sq (k:ℕ) : (amp k)^2=2^k/(k.factorial:ℝ) := by
  rw [amp,div_pow,←pow_mul,Nat.mul_comm k 2,pow_mul,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]

theorem xi_memLp (k:ℕ) : MemLp (xi k) 2 gauss := by
  apply (memLp_two_iff_integrable_sq_norm (by unfold xi; fun_prop)).2
  have h : Integrable (fun z:ℂ => ‖z‖^(2*k)) gauss :=
    Integrable.of_integral_ne_zero ((radial k).trans_ne (by positivity))
  simp_rw [xi_eq,norm_mul,norm_pow,mul_pow,←pow_mul,Nat.mul_comm k 2]
  exact h.const_mul _

private theorem zero_power {k:ℕ} (hk:0<k) : (∫z:ℂ,z^k ∂gauss)=0 := by
  simpa [hk.ne'] using mixed k 0

theorem xi_mean {k:ℕ} (hk:0<k) : (∫z:ℂ,(xi k z).re ∂gauss)=0 := by
  refine (integral_re ((xi_memLp k).integrable (by norm_num : 1≤(2:ℝ≥0∞)))).trans ?_
  change (∫z:ℂ,xi k z ∂gauss).re=0
  simp_rw [xi_eq,integral_const_mul,zero_power hk,mul_zero,Complex.zero_re]

theorem xi_im_sq {k:ℕ} (hk:0<k) : (∫z:ℂ,(xi k z).im^2 ∂gauss)=(2:ℝ)^k/2 := by
  have integ := (memLp_two_iff_integrable_sq_norm (xi_memLp k).aestronglyMeasurable).1 (xi_memLp k)
  have c (z:ℂ) : (xi k z)^2=((amp k:ℂ)^2)*z^(2*k) := by rw [xi_eq,mul_pow,←pow_mul,Nat.mul_comm]
  have p : Integrable (fun z:ℂ=>(xi k z)^2) gauss :=
    (integrable_norm_iff (by unfold xi; fun_prop)).mp (by simpa only [norm_pow] using integ)
  have zero : (∫z:ℂ,((xi k z)^2).re ∂gauss)=0 := by
    refine (integral_re p).trans ?_
    change (∫z:ℂ,xi k z^2 ∂gauss).re=0
    simp_rw [c,integral_const_mul,zero_power (by omega : 0<2*k),mul_zero,Complex.zero_re]
  have point (z:ℂ) : (xi k z).im^2=(‖xi k z‖^2-((xi k z)^2).re)/2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [pow_two,Complex.mul_re]
    ring
  simp_rw [point,integral_div]
  have ir : Integrable (fun z:ℂ=>((xi k z)^2).re) gauss := p.re
  rw [integral_sub integ ir,zero,sub_zero]
  simp_rw [xi_eq,norm_mul,mul_pow,norm_pow,←pow_mul,Nat.mul_comm k 2,integral_const_mul]
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,amp_sq,radial]
  field_simp

/-- The signed ordinary Laguerre polynomial at 2|z|² in coefficient form. -/
def diagonal (k:ℕ) (z:ℂ) : ℝ := (-1:ℝ)^k * ∑ j ∈ range (k+1),
  ((-2:ℝ)^j*k.choose j/(j.factorial:ℝ))*‖z‖^(2*j)

private theorem radial_lp (j:ℕ) : MemLp (fun z:ℂ=>‖z‖^(2*j)) 2 gauss := by
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).2
  have h := Integrable.of_integral_ne_zero ((radial (2*j)).trans_ne (by positivity))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),←pow_mul,Nat.mul_comm (2*j) 2] using h

theorem diagonal_memLp (k:ℕ) : MemLp (diagonal k) 2 gauss :=
  (memLp_finsetSum (range (k+1)) (fun j _ => (radial_lp j).const_mul ((-2:ℝ)^j*k.choose j/(j.factorial:ℝ)))).const_mul _

theorem diagonal_mean (k:ℕ) : (∫z:ℂ, diagonal k z ∂gauss)=1 := by
  unfold diagonal
  rw [integral_const_mul,integral_finsetSum _ (fun j _=>((radial_lp j).integrable (by norm_num : 1≤(2:ℝ≥0∞))).const_mul _)]
  simp_rw [integral_const_mul,radial]
  have cancel (j:ℕ) : ((-2:ℝ)^j*k.choose j/(j.factorial:ℝ))*j.factorial = (-2:ℝ)^j*k.choose j := div_mul_cancel₀ _ (by positivity)
  simp_rw [cancel]
  have h := add_pow (-2:ℝ) 1 k
  norm_num [one_pow] at h
  rw [←h,←mul_pow]; norm_num

theorem integral_rotation (θ:Circle) (F:ℂ→ℝ) :
    (∫z:ℂ,F (rotation θ z) ∂gauss)=∫z:ℂ,F z ∂gauss := by
  unfold gauss
  have hm : Measurable (fun z:ℂ => ENNReal.ofReal (Real.exp (-‖z‖^2)/Real.pi)) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  have e := (rotation θ).measurePreserving.integral_comp (rotation θ).toHomeomorph.measurableEmbedding
    (fun z:ℂ => (ENNReal.ofReal (Real.exp (-‖z‖^2)/Real.pi)).toReal • F z)
  simpa only [(rotation θ).norm_map] using e

theorem xi_sign_symmetry {k:ℕ} (hk:0<k) (t:ℝ) :
    (∫z:ℂ, ‖1-(t:ℂ)*xi k z‖ ∂gauss)=∫z:ℂ, ‖1+(t:ℂ)*xi k z‖ ∂gauss := by
  let w:=Complex.exp (((Real.pi/k:ℝ):ℂ)*I)
  have hw : ‖w‖=1 := Complex.norm_exp_ofReal_mul_I _
  let θ : Circle:=⟨w,by simpa [Submonoid.unitSphere] using hw⟩
  have wp : w^k= -1 := by
    dsimp [w]; rw [←Complex.exp_nat_mul]
    convert Complex.exp_pi_mul_I using 2
    push_cast; field_simp [show (k:ℂ)≠0 by exact_mod_cast hk.ne']
  have r (z:ℂ) : xi k (rotation θ z)= -xi k z := by
    simp only [xi_eq,rotation_apply,show (θ:ℂ)=w from rfl,mul_pow,wp]; ring
  have e:=integral_rotation θ (fun z=>‖1+(t:ℂ)*xi k z‖)
  simpa only [r,mul_neg,←sub_eq_add_neg] using e

end GagatsosFockGaussianMoments
