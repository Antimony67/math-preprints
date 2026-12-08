import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All mixed holomorphic and antiholomorphic monomial moments of the
unnormalized circular complex Gaussian, using Lebesgue measure on the plane. -/
noncomputable section
namespace WignerComplexGaussianMoments
open MeasureTheory Complex
open scoped ComplexConjugate

private theorem radial_moment (k : ℕ) :
    (∫ z : ℂ, ‖z‖^k * Real.exp (-‖z‖^2)) =
      Real.pi * Real.Gamma (((k:ℝ)+2)/2) := by
  simpa only [Real.rpow_natCast,Real.rpow_two, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] using
    (Complex.integral_rpow_mul_exp_neg_rpow (p:=2) (q:=(k:ℝ)) (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) k]))

theorem integrable_mixed_moment (m n : ℕ) :
    Integrable (fun z : ℂ => (Real.exp (-‖z‖^2) : ℂ) * z^m * (star z)^n) := by
  have pos : 0 < ∫ z : ℂ, ‖z‖^(m+n) * Real.exp (-‖z‖^2) := by
    rw [radial_moment]
    exact mul_pos Real.pi_pos (Real.Gamma_pos_of_pos (by positivity))
  refine (Integrable.of_integral_ne_zero pos.ne').mono' (by fun_prop) (.of_forall (fun z => ?_))
  simp only [norm_mul,norm_pow,norm_star,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),pow_add]
  exact le_of_eq (by ring)

private theorem diagonal (m : ℕ) :
    (∫ z : ℂ, (Real.exp (-‖z‖^2):ℂ) * z^m * (star z)^m) =
      (Real.pi:ℂ) * m.factorial := by
  have eq (z : ℂ) : (Real.exp (-‖z‖^2):ℂ) * z^m * (star z)^m =
      ( (‖z‖^(2*m) * Real.exp (-‖z‖^2) : ℝ) : ℂ) := by
    rw [mul_assoc,←mul_pow,Complex.star_def,Complex.mul_conj',←pow_mul,Complex.ofReal_mul,
      Complex.ofReal_pow]
    ring
  simp_rw [eq]
  rw [integral_complex_ofReal,radial_moment]
  push_cast
  rw [show ((2:ℝ)*m+2)/2=m+1 by ring,Real.Gamma_nat_eq_factorial]
  push_cast
  rfl

private theorem off_diagonal (m n : ℕ) (hmn : m≠n) :
    (∫ z : ℂ, (Real.exp (-‖z‖^2):ℂ) * z^m * (star z)^n) = 0 := by
  let N := m+n+1
  have hN : N≠0 := by dsimp only [N]; omega
  let w := Complex.exp (2*Real.pi*I/N)
  have prim : IsPrimitiveRoot w N := Complex.isPrimitiveRoot_exp N hN
  have hw := prim.norm'_eq_one hN
  let θ : Circle := ⟨w,by simpa [Submonoid.unitSphere] using hw⟩
  let F := fun z : ℂ => (Real.exp (-‖z‖^2):ℂ) * z^m * (star z)^n
  let C := w^m * (star w)^n
  have rot : ∀ z, F (rotation θ z) = C * F z := by
    intro z
    simp only [F,C,rotation_apply,show (θ:ℂ)=w from rfl,norm_mul,hw,one_mul,mul_pow,star_mul']
    ring
  have fixed := (rotation θ).measurePreserving.integral_comp
    (rotation θ).toHomeomorph.measurableEmbedding F
  simp_rw [rot] at fixed
  rw [integral_const_mul] at fixed
  have bad : C≠1 := by
    intro he
    have unit : star w*w=1 := by rw [Complex.star_def,Complex.conj_mul',hw]; norm_num
    have eq : w^m=w^n := by
      calc
        _ = (w^m*(star w)^n)*w^n := by rw [mul_assoc,←mul_pow,unit,one_pow,mul_one]
        _ = _ := by change C*w^n=w^n; rw [he,one_mul]
    exact hmn (prim.pow_inj (by dsimp only [N]; omega) (by dsimp only [N]; omega) eq)
  change (∫ z, F z) = 0
  exact (mul_eq_zero.mp (show (C-1)*(∫ z, F z)=0 by rw [sub_mul,fixed,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr bad)

/-- The unnormalized complex Gaussian on the plane has diagonal mixed
moments π m! and all other mixed monomial moments vanish. -/
theorem mixed_moment (m n : ℕ) :
    (∫ z : ℂ, (Real.exp (-‖z‖^2):ℂ) * z^m * (star z)^n) =
      if m=n then (Real.pi:ℂ) * m.factorial else 0 := by
  split_ifs with h
  · subst n
    exact diagonal m
  · exact off_diagonal m n h

#print axioms integrable_mixed_moment
#print axioms mixed_moment
end WignerComplexGaussianMoments
