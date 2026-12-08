import Campaign.WignerEllipse
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Align an arbitrary real-linear phase-space ellipse using a rotation.
The representation z ↦ αz + β conj(z) includes any area-preserving real
linear change of the position and momentum coordinates. -/
noncomputable section
namespace WignerLinearEllipse
open Complex WignerFiniteSharp WignerExtremizer
open scoped ComplexConjugate

def linear (a b z : ℂ) : ℂ := a*z+b*conj z

private def phase (a : ℂ) : Circle := Circle.exp a.arg

private theorem polar (a : ℂ) : (‖a‖:ℂ) * (phase a : ℂ) = a :=
  Complex.norm_mul_exp_arg_mul_I a

theorem principal_axes (a b : ℂ) : ∃ u : Circle, ∀ z : ℂ,
    ‖linear a b (u*z)‖^2 = (‖a‖-‖b‖)^2*z.re^2 + (‖a‖+‖b‖)^2*z.im^2 := by
  obtain ⟨θ,hθ⟩ := Circle.exp_surjective (-(phase b)/(phase a))
  let u := Circle.exp (θ/2)
  have usq : u*u = -(phase b)/(phase a) := by
    rw [←hθ]; dsimp [u]; rw [←Circle.exp_add]; congr 1; ring
  have rel : -(phase b)*u⁻¹ = phase a*u := by
    have h : -(phase b) = (u*u)*phase a := by rw [usq]; simp
    rw [h]
    calc
      _ = (phase a*u)*(u*u⁻¹) := by ac_rfl
      _ = _ := by simp
  have coeff : ((phase b:Circle):ℂ) * conj (u:ℂ) = -((phase a:ℂ)*(u:ℂ)) := by
    have h := congrArg (fun v : Circle => (v:ℂ)) rel
    simp only [Circle.coe_mul, Circle.coe_neg, Circle.coe_inv_eq_conj,neg_mul] at h
    linear_combination -h
  refine ⟨u,?_⟩
  intro z
  have eq : linear a b ((u:ℂ)*z) =
      ((phase a : ℂ)*(u:ℂ)) * ((‖a‖:ℂ)*z-(‖b‖:ℂ)*conj z) := by
    unfold linear
    rw [map_mul]
    conv_lhs => rw [←polar a,←polar b]
    calc
      _ = (‖a‖:ℂ)*((phase a:ℂ)*(u:ℂ))*z +
          (‖b‖:ℂ)*((phase b:ℂ)*conj (u:ℂ))*conj z := by ring
      _ = _ := by rw [coeff]; ring
  rw [eq,norm_mul,norm_mul,Circle.norm_coe,Circle.norm_coe,one_mul,one_mul,Complex.sq_norm,
    Complex.normSq_apply]
  simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  ring


private theorem rephase (n : ℕ) (c : ℕ → ℂ) (u : Circle) :
    rotated n (fun k => c k*(u:ℂ)^k) 1 = rotated n c u := by
  unfold rotated
  apply Finset.sum_congr rfl
  intro k _
  congr 2
  change c k*(u:ℂ)^k / _ * (1:ℂ)^k = c k / _ * (u:ℂ)^k
  ring

/-- In a centered, arbitrarily oriented symplectic ellipse the radius bound
is a conclusion about the original state, with no separate hypotheses on
its oscillator rotations. The determinant condition is exact. -/
theorem linear_ellipse (n : ℕ) (c : ℕ → ℂ) (hc : c n ≠ 0)
    (a b : ℂ) (det : ‖a‖^2-‖b‖^2=1) {r : ℝ} (hr : 0<r)
    (neg : ∃ x p : ℝ, (wigner (gaussianState (rotated n c 1)) x p).re < 0)
    (cover : ∀ x p : ℝ, (wigner (gaussianState (rotated n c 1)) x p).re < 0 →
      ‖linear a b (⟨x,p⟩:ℂ)‖^2 ≤ r^2) :
    1/2 ≤ r^2 ∧ (r^2 ≤ 31/60 → n=1) := by
  obtain ⟨u,axes⟩ := principal_axes a b
  let d := fun k : ℕ => c k*(↑u⁻¹:ℂ)^k
  have du : rotated n d 1 = rotated n c u⁻¹ := rephase n c _
  have dc : d n ≠ 0 :=
    mul_ne_zero hc (pow_ne_zero _ (Circle.coe_ne_zero _))
  have forward (z : ℂ) : wigner (gaussianState (rotated n d 1)) z.re z.im =
      wigner (gaussianState (rotated n c 1)) ((u:ℂ)*z).re ((u:ℂ)*z).im := by
    rw [du,WignerFiniteRotation.wigner_rotated,←Circle.coe_inv_eq_conj,inv_inv]
  have dneg : ∃ x p : ℝ, (wigner (gaussianState (rotated n d 1)) x p).re < 0 := by
    obtain ⟨x,p,h⟩ := neg
    let z : ℂ := (↑u⁻¹:ℂ)*(⟨x,p⟩:ℂ)
    refine ⟨z.re,z.im,?_⟩
    rw [forward]
    have eq : (u:ℂ)*z = (⟨x,p⟩:ℂ) := by
      change (u:ℂ)*((↑u⁻¹:ℂ)*_) = _
      rw [←mul_assoc,←Circle.coe_mul,mul_inv_cancel]
      exact one_mul _
    simpa only [eq] using h
  let l := ‖a‖-‖b‖
  let h := ‖a‖+‖b‖
  have lt : ‖b‖<‖a‖ := by
    by_contra! hh
    have := pow_le_pow_left₀ (norm_nonneg a) hh 2
    linarith
  have lp : 0<l := sub_pos.mpr lt
  have hp : 0<h := by dsimp [h]; linarith [norm_nonneg b]
  have lh : l≤h := by dsimp [l,h]; linarith [norm_nonneg b]
  have det' : l*h=1 := by dsimp [l,h]; nlinarith only [det]
  have inner (x p : ℝ) (hn : (wigner (gaussianState (rotated n d 1)) x p).re < 0) :
      (x/(r/l))^2+(p/(r/h))^2 ≤ 1 := by
    let z : ℂ := ⟨x,p⟩
    have hn' : (wigner (gaussianState (rotated n c 1)) ((u:ℂ)*z).re ((u:ℂ)*z).im).re < 0 := by
      rw [←forward]; exact hn
    have hz := cover _ _ hn'
    change ‖linear a b ((u:ℂ)*z)‖^2 ≤ _ at hz
    rw [axes] at hz
    change l^2*x^2+h^2*p^2 ≤ r^2 at hz
    rw [div_div_eq_mul_div,div_div_eq_mul_div,div_pow,div_pow,←add_div,div_le_one (sq_pos_of_pos hr)]
    nlinarith only [hz]
  have out := WignerEllipse.sharp_finite_ellipse n d dc (div_pos hr hp)
    (div_le_div_of_nonneg_left hr.le lp lh) dneg inner
  simpa only [div_mul_div_comm,det',div_one,←sq] using out

#print axioms linear_ellipse
end WignerLinearEllipse
