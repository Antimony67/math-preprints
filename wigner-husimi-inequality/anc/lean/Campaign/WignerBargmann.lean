import Campaign.WignerHusimi
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! In one mode the Gaussian-window coherent-state transform is the
restriction of an entire Fourier–Laplace transform with quadratic growth.
We omit the zero-free conventional Bargmann prefactor. -/
noncomputable section
namespace WignerBargmann
open MeasureTheory Complex Filter Set
open scoped Topology

def kernel (f : ℝ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  f t * Complex.exp ((-Real.pi*t^2/2 : ℝ) + z*t)

def transform (f : ℝ → ℂ) (z : ℂ) := ∫ t : ℝ, kernel f z t

def majorant (f : ℝ → ℂ) (t : ℝ) := ‖f t‖ * Real.exp (-t^2/2)

private theorem majorant_integrable {f : ℝ → ℂ} (h₂ : MemLp f 2) :
    Integrable (majorant f) := by
  have G : MemLp (fun t : ℝ => Real.exp (-t^2/2)) 2 := by
    apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
    have h : Integrable (fun t : ℝ => Real.exp (-1*t^2)) := integrable_exp_neg_mul_sq zero_lt_one
    convert h using 1
    ext t
    simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ←Real.exp_nat_mul]
    ring_nf
  exact h₂.norm.integrable_mul G

private theorem ker_norm (f : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    ‖kernel f z t‖ = ‖f t‖ * Real.exp (-Real.pi*t^2/2+z.re*t) := by
  simp only [kernel, norm_mul, Complex.norm_exp, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

private theorem exponent_bound (L t : ℝ) :
    -Real.pi*t^2/2+L*|t| ≤ -t^2/2+L^2/2 := by
  have hπ := mul_le_mul_of_nonneg_right Real.two_le_pi (sq_nonneg t)
  nlinarith only [sq_nonneg (L-|t|),sq_abs t,hπ]

private theorem mul_re_le (z : ℂ) (t : ℝ) : z.re*t ≤ ‖z‖*|t| := by
  calc
    z.re*t ≤ |z.re*t| := le_abs_self _
    _ = |z.re| * |t| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _)

private theorem pointwise (f : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    ‖kernel f z t‖ ≤ Real.exp (‖z‖^2/2)*majorant f t := by
  rw [ker_norm,majorant,←mul_assoc,mul_comm (Real.exp _) ‖f t‖,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  linarith only [exponent_bound ‖z‖ t,mul_re_le z t]

theorem integrable_kernel {f : ℝ → ℂ} (hm : Measurable f) (h₂ : MemLp f 2) (z : ℂ) :
    Integrable (kernel f z) := by
  exact ((majorant_integrable h₂).const_mul (Real.exp (‖z‖^2/2))).mono'
    (by unfold kernel; fun_prop) (.of_forall (pointwise f z))

theorem norm_transform_le {f : ℝ → ℂ} (h₂ : MemLp f 2) (z : ℂ) :
    ‖transform f z‖ ≤ (∫ t : ℝ, majorant f t)*Real.exp (‖z‖^2/2) := by
  unfold transform
  calc
    _ ≤ ∫ t : ℝ, Real.exp (‖z‖^2/2)*majorant f t :=
      norm_integral_le_of_norm_le ((majorant_integrable h₂).const_mul _) (.of_forall (pointwise f z))
    _ = _ := by rw [integral_const_mul,mul_comm]

theorem differentiable_transform {f : ℝ → ℂ} (hm : Measurable f) (h₂ : MemLp f 2) :
    Differentiable ℂ (transform f) := by
  intro z₀
  let L := ‖z₀‖+2
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ))
    (F := kernel f) (F' := fun z (t : ℝ) => kernel f z t * t)
    (bound := fun t => Real.exp (L^2/2)*majorant f t)
    (Metric.ball_mem_nhds z₀ (show (0:ℝ)<1 by norm_num))
  apply HasDerivAt.differentiableAt (f' := ∫ t : ℝ, kernel f z₀ t * t)
  apply (hi _ (integrable_kernel hm h₂ z₀) _ _
    ((majorant_integrable h₂).const_mul _) _).2
  · exact .of_forall fun z => by unfold kernel; fun_prop
  · unfold kernel
    fun_prop
  · filter_upwards with t z hz
    have hn : ‖z‖ < ‖z₀‖+1 := by
      have hh := norm_add_le (z-z₀) z₀
      rw [sub_add_cancel] at hh
      rw [Metric.mem_ball,dist_eq_norm] at hz
      linarith
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,ker_norm,majorant]
    calc
      _ ≤ (‖f t‖*Real.exp (-Real.pi*t^2/2+z.re*t))*Real.exp |t| := by
        gcongr; exact (Real.add_one_le_exp _).trans' (by linarith)
      _ = ‖f t‖*Real.exp (-Real.pi*t^2/2+z.re*t+|t|) := by rw [mul_assoc,←Real.exp_add]
      _ ≤ ‖f t‖*Real.exp (-t^2/2+L^2/2) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right hn.le (abs_nonneg t)
        have bound := exponent_bound L t
        dsimp [L] at bound ⊢
        linarith only [bound,hmul,mul_re_le z t,abs_nonneg t]
      _ = _ := by rw [Real.exp_add]; ring
  · filter_upwards with t z hz
    unfold kernel
    convert (((hasDerivAt_id z).mul_const (t:ℂ)).const_add ((-Real.pi*t^2/2:ℝ):ℂ)).cexp.const_mul
      (f t) using 1
    · simp
    · simp; ring

/-- The imaginary axis is the ordinary Fourier transform of the
Gaussian-weighted signal. -/
theorem transform_on_frequency (f : ℝ → ℂ) (p : ℝ) :
    transform f (((-2*Real.pi*p:ℝ):ℂ)*I) =
    FourierTransform.fourier (fun t : ℝ => f t * (Real.exp (-Real.pi*t^2/2):ℝ)) p := by
  rw [transform, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with t
  simp only [kernel, Complex.exp_add, RCLike.inner_apply, conj_trivial,
    Complex.ofReal_exp, Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat,smul_eq_mul]
  ring_nf

/-- A scalar positive factor relates the measured coherent overlap to the
entire transform at the complex phase-space coordinate. -/
theorem coherent_overlap (f : ℝ → ℂ) (a k : ℝ) :
    ∫ t : ℝ, f t * WignerHusimi.window a k t =
    (Real.exp (-Real.pi*a^2/2):ℝ) *
        transform f (((Real.pi*a:ℝ):ℂ)-((Real.pi*k:ℝ):ℂ)*I) := by
  rw [transform, ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [WignerHusimi.window,kernel,Complex.ofReal_exp]
  simp only [Real.norm_eq_abs,sq_abs, RCLike.inner_apply, conj_trivial]
  have he : ((-Real.pi*(t-a)^2/2:ℝ):ℂ) - ((Real.pi*(k*t):ℝ):ℂ)*I =
      ((-Real.pi*a^2/2:ℝ):ℂ) + (((-Real.pi*t^2/2:ℝ):ℂ) +
         (((Real.pi*a:ℝ):ℂ)-((Real.pi*k:ℝ):ℂ)*I)*t) := by push_cast; ring
  rw [he, Complex.exp_add]
  ring

#print axioms transform_on_frequency
#print axioms coherent_overlap
#print axioms norm_transform_le
#print axioms differentiable_transform
end WignerBargmann
