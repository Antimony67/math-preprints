import Campaign.WignerSlicePolynomial
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-! Direct evaluation of the Wigner integral of the first excited mode.
The wavefunction is deliberately unnormalized; normalization is a positive
factor in its Wigner distribution. Units have ℏ = 1. -/
open MeasureTheory ProbabilityTheory Complex
open scoped Topology
namespace WignerExtremizer

private noncomputable abbrev γ : Measure ℝ := gaussianReal 0 (1/2)
private noncomputable def moment (n : ℕ) (z : ℂ) :=
  ∫ t : ℝ, (t:ℂ)^n * Complex.exp (z*t) ∂γ

private theorem moment_deriv (n : ℕ) (z : ℂ) :
    HasDerivAt (moment n) (moment (n+1) z) z := by
  have hz : z.re ∈ interior (integrableExpSet id γ) := by simp [integrableExpSet_id_gaussianReal]
  unfold moment
  simpa using hasDerivAt_integral_pow_mul_exp hz n

private theorem moment_zero (z : ℂ) : moment 0 z = Complex.exp (z^2/4) := by
  have eq := complexMGF_id_gaussianReal (μ:=0) (v:=(1/2)) z
  unfold moment γ
  simp only [pow_zero, one_mul]
  rw [show (∫ t : ℝ, Complex.exp (z*t) ∂gaussianReal 0 (1/2)) = complexMGF id (gaussianReal 0 (1/2)) z by rfl,eq]
  norm_num
  ring_nf

private theorem moment_one (z : ℂ) : moment 1 z = (z/2)*Complex.exp (z^2/4) := by
  have d : HasDerivAt (fun y : ℂ => Complex.exp (y^2/4)) ((z/2)*Complex.exp (z^2/4)) z := by
    convert ((hasDerivAt_pow 2 z).div_const 4).cexp using 1
    ring
  have h := moment_deriv 0 z
  rw [funext moment_zero] at h
  exact h.unique d

private theorem moment_two (z : ℂ) : moment 2 z = (1/2+z^2/4)*Complex.exp (z^2/4) := by
  have base := ((hasDerivAt_pow 2 z).div_const 4).cexp
  have d : HasDerivAt (fun y : ℂ => (y/2)*Complex.exp (y^2/4))
      ((1/2+z^2/4)*Complex.exp (z^2/4)) z := by
    convert ((hasDerivAt_id z).div_const 2).mul base using 1
    · ext t; simp
    · simp; ring
  have h := moment_deriv 1 z
  rw [funext moment_one] at h
  exact h.unique d


/-- The conventional Wigner transform for ℏ=1, after writing the lag as 2t. -/
noncomputable def wigner (f : ℝ → ℂ) (x p : ℝ) : ℂ :=
  (1/(Real.pi:ℂ)) * ∫ t : ℝ, f (x+t) * star (f (x-t)) * Complex.exp ((-2*p*t:ℝ)*I)

/-- A nonzero constant multiple of the first Hermite function. -/
noncomputable def firstMode (x : ℝ) : ℂ := (x * Real.exp (-x^2/2) : ℝ)

private theorem kernel (x p t : ℝ) :
    firstMode (x+t) * star (firstMode (x-t)) * Complex.exp ((-2*p*t:ℝ)*I) =
      (Real.exp (-x^2) : ℂ) * (Complex.exp (-(t:ℂ)^2) *
        (((x:ℂ)^2-(t:ℂ)^2)*Complex.exp (((-2*p:ℝ):ℂ)*I*t))) := by
  have quad : -(x+t)^2/2 + (-(x-t)^2/2) = -x^2-t^2 := by ring
  have prod : Real.exp (-(x+t)^2/2)*Real.exp (-(x-t)^2/2) =
      Real.exp (-x^2)*Real.exp (-t^2) := by rw [← Real.exp_add,quad,sub_eq_add_neg,Real.exp_add]
  have pure : ((x+t)*Real.exp (-(x+t)^2/2)) * ((x-t)*Real.exp (-(x-t)^2/2)) =
      Real.exp (-x^2) * (Real.exp (-t^2)*(x^2-t^2)) := by
    calc
      _ = (Real.exp (-(x+t)^2/2)*Real.exp (-(x-t)^2/2))*((x+t)*(x-t)) := by ring
      _ = _ := by rw [prod]; ring
  unfold firstMode
  rw [Complex.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul,pure]
  push_cast
  ring_nf

private theorem weighted_moment (x : ℝ) (z : ℂ) :
    (∫ t : ℝ, Complex.exp (-(t:ℂ)^2)*(((x:ℂ)^2-(t:ℂ)^2)*Complex.exp (z*t))) =
      (Real.sqrt Real.pi : ℂ) *((x:ℂ)^2-(1/2+z^2/4))*Complex.exp (z^2/4) := by
  let h := WignerSlicePolynomial.gaussian_convert
    (fun t : ℝ => ((x:ℂ)^2-(t:ℂ)^2)*Complex.exp (z*t))
  have hsp : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hz : z.re ∈ interior (integrableExpSet id γ) := by simp [integrableExpSet_id_gaussianReal]
  have hi0 := integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hz 0
  have hi2 := integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hz 2
  have e : (∫ t : ℝ, (((x:ℂ)^2-(t:ℂ)^2)*Complex.exp (z*t)) ∂γ) =
      (x:ℂ)^2*moment 0 z - moment 2 z := by
    simp only [sub_mul]
    rw [integral_sub]
    · simp [moment, mul_comm, integral_mul_const]
    · exact (by simpa using hi0 : Integrable (fun t : ℝ => Complex.exp (z*t)) γ).const_mul _
    · simpa using hi2
  rw [show (∫ t : ℝ, (((x:ℂ)^2-(t:ℂ)^2)*Complex.exp (z*t)) ∂γ) =
      _ from e, moment_zero, moment_two] at h
  field_simp [hsp] at h
  simp only [←mul_assoc] at h ⊢
  linear_combination -(1/8 : ℂ)*h

theorem wigner_firstMode (x p : ℝ) : wigner firstMode x p =
    (((Real.sqrt Real.pi / Real.pi) * Real.exp (-(x^2+p^2)) *
       (x^2+p^2-1/2) : ℝ) : ℂ) := by
  unfold wigner
  simp_rw [kernel]
  rw [integral_const_mul, weighted_moment]
  have square : (((-2*p:ℝ):ℂ)*I)^2/4 = -(p:ℂ)^2 := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
  rw [square]
  rw [neg_add, Real.exp_add]
  push_cast
  ring

theorem negative_iff (x p : ℝ) : (wigner firstMode x p).re < 0 ↔ x^2+p^2 < 1/2 := by
  rw [wigner_firstMode, Complex.ofReal_re]
  have pos : 0 < Real.sqrt Real.pi / Real.pi * Real.exp (-(x^2+p^2)) := by positivity
  rw [mul_neg_iff]
  constructor
  · rintro (⟨_,h⟩|⟨h,_⟩) <;> linarith
  · intro h; exact Or.inl ⟨pos,by linarith⟩

#print axioms wigner_firstMode
#print axioms negative_iff
end WignerExtremizer
