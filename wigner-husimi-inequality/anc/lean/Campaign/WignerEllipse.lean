import Campaign.WignerAffineMode
import Campaign.WignerFiniteRotation

/-! A single axis-aligned ellipse implies the family of strip inequalities
used by the finite-rank theorem, for any exactly rotation-covariant phase
space function. Coordinates and the rotation action are explicit. -/
noncomputable section
namespace WignerEllipse
open Complex

def outside (A B x p : ℝ) : Prop := A^2*B^2 < B^2*x^2+A^2*p^2

def quarter : Circle := ⟨I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

def width (A B : ℝ) (u : Circle) : ℝ := by
  classical
  exact if u=quarter then B else A

theorem rotation_outside (A B : ℝ) (hB : 0<B) (hBA : B≤A)
    (u : Circle) (x p : ℝ) (hx : width A B u < |x|) :
    outside A B ((u:ℂ)*(⟨x,p⟩:ℂ)).re ((u:ℂ)*(⟨x,p⟩:ℂ)).im := by
  have hA : 0<A := hB.trans_le hBA
  by_cases h : u=quarter
  · subst u
    simp only [width] at hx
    have hh : B^2<x^2 := sq_lt_sq.mpr (by rwa [abs_of_pos hB])
    change A^2*B^2 < B^2*(I*(⟨x,p⟩:ℂ)).re^2 + A^2*(I*(⟨x,p⟩:ℂ)).im^2
    rw [I_mul_re,I_mul_im]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hh (sq_pos_of_pos hA))
      (le_add_of_nonneg_left (by positivity))
  · simp only [width,ite_eq_right h] at hx
    set w := (u:ℂ)*(⟨x,p⟩:ℂ)
    have unit : normSq (u:ℂ) = 1 := by rw [normSq_eq_norm_sq,Circle.norm_coe,one_pow]
    have norm : w.re^2+w.im^2=x^2+p^2 := by
      have eq := Complex.normSq_mul (u:ℂ) (⟨x,p⟩:ℂ)
      rw [unit,one_mul] at eq
      simp only [normSq_apply] at eq
      simpa only [w,pow_two] using eq
    have hh : A^2 < x^2 := sq_lt_sq.mpr (by rwa [abs_of_pos hA])
    have ht : A^2 < w.re^2+w.im^2 := by rw [norm]; nlinarith [sq_nonneg p]
    have scale := mul_lt_mul_of_pos_right ht (sq_pos_of_pos hB)
    have comparison := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hB.le hBA 2) (sq_nonneg w.im)
    change A^2*B^2 < B^2*w.re^2+A^2*w.im^2
    nlinarith only [scale,comparison]

open WignerFiniteSharp WignerExtremizer

/-- A fixed ellipse supplies the input to the strip theorem as soon as the
rotation identity for the finite Hermite family is available. -/
theorem area_gap_of_rotation {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℂ) (hc : c n ≠ 0)
    {A B : ℝ} (hB : 0<B) (hBA : B≤A)
    (cover : ∀ x p : ℝ, outside A B x p →
      0 ≤ (wigner (gaussianState (rotated n c 1)) x p).re)
    (cov : ∀ (u : Circle) (x p : ℝ), wigner (gaussianState (rotated n c u)) x p =
      wigner (gaussianState (rotated n c 1))
        ((↑u⁻¹:ℂ)*(⟨x,p⟩:ℂ)).re ((↑u⁻¹:ℂ)*(⟨x,p⟩:ℂ)).im) :
    (31:ℝ)/60 < A*B := by
  apply finite_hermite_area_gap n hn c hc (fun u => width A B u⁻¹) A B
  · intro u
    by_cases h : u⁻¹=quarter
    · simpa [width,h] using hB.le
    · simpa [width,h] using hB.le.trans hBA
  · intro u
    by_cases h : u⁻¹=quarter
    · simpa [width,h] using hBA
    · simp [width,h]
  · exact ⟨quarter⁻¹,by simp [width]⟩
  · intro u x hx p
    rw [cov]
    exact cover _ _ (rotation_outside A B hB hBA u⁻¹ x p hx)

/-- Cross multiplication for the usual axis-aligned ellipse equation. -/
theorem outside_iff {A B : ℝ} (hA : 0<A) (hB : 0<B) (x p : ℝ) :
    outside A B x p ↔ 1 < (x/A)^2+(p/B)^2 := by
  unfold outside
  field_simp [hA.ne',hB.ne']

/-- Combine the disk formula in rank one with the strict high-rank bound.
The input is a single axis-aligned enclosing ellipse together with the
rotation identity for the curve of states. -/
theorem sharp_bound_of_rotation (n : ℕ) (c : ℕ → ℂ) (hc : c n ≠ 0)
    {A B : ℝ} (hB : 0<B) (hBA : B≤A)
    (negative : ∃ x p : ℝ, (wigner (gaussianState (rotated n c 1)) x p).re < 0)
    (cover : ∀ x p : ℝ, (wigner (gaussianState (rotated n c 1)) x p).re < 0 →
      (x/A)^2+(p/B)^2 ≤ 1)
    (cov : ∀ (u : Circle) (x p : ℝ), wigner (gaussianState (rotated n c u)) x p =
      wigner (gaussianState (rotated n c 1))
        ((↑u⁻¹:ℂ)*(⟨x,p⟩:ℂ)).re ((↑u⁻¹:ℂ)*(⟨x,p⟩:ℂ)).im) :
    1/2 ≤ A*B ∧ (A*B ≤ 31/60 → n=1) := by
  cases n with
  | zero =>
    obtain ⟨x,p,h⟩ := negative
    rw [WignerAffineMode.rotated_zero] at h
    exact False.elim ((WignerAffineMode.nonnegative_constant _ _ _).not_gt h)
  | succ k =>
    cases k with
    | zero =>
      rw [WignerAffineMode.rotated_one] at cover
      have hc1 := weight_ne_zero c hc
      have hcoeff : weight c 1 * ((1:Circle):ℂ) * (Real.sqrt 2:ℂ) ≠ 0 := by
        change weight c 1 * (1:ℂ) * _ ≠ 0
        rw [mul_one]
        exact mul_ne_zero hc1 (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne')
      exact ⟨WignerAffineMode.ellipse_area_bound _ _ hcoeff A B hB hBA cover,fun _ => rfl⟩
    | succ k =>
      have bound := area_gap_of_rotation (by omega : 2≤k+2) c hc hB hBA
        (fun x p h => le_of_not_gt (fun neg =>
          ((outside_iff (hB.trans_le hBA) hB x p).mp h).not_ge (cover x p neg))) cov
      exact ⟨(by norm_num : (1:ℝ)/2 ≤ 31/60).trans bound.le,
        fun h => False.elim (bound.not_ge h)⟩

/-- Single-state sharp ellipse theorem in canonical coordinates. Both the
nonempty negative domain and its containment are statements about the usual
Wigner integral of the given finite Hermite state. -/
theorem sharp_finite_ellipse (n : ℕ) (c : ℕ → ℂ) (hc : c n ≠ 0)
    {A B : ℝ} (hB : 0<B) (hBA : B≤A)
    (negative : ∃ x p : ℝ, (wigner (gaussianState (rotated n c 1)) x p).re < 0)
    (cover : ∀ x p : ℝ, (wigner (gaussianState (rotated n c 1)) x p).re < 0 →
      (x/A)^2+(p/B)^2 ≤ 1) :
    1/2 ≤ A*B ∧ (A*B ≤ 31/60 → n=1) := by
  apply sharp_bound_of_rotation n c hc hB hBA negative cover
  intro u x p
  rw [Circle.coe_inv_eq_conj]
  exact WignerFiniteRotation.wigner_rotated n c u (⟨x,p⟩:ℂ)

/-- The sharp disk radius and the gap to higher Hermite rank, in units ℏ=1.
No additional angular or Fourier hypothesis is needed. -/
theorem sharp_finite_disk (n : ℕ) (c : ℕ → ℂ) (hc : c n ≠ 0)
    {r : ℝ} (hr : 0<r)
    (negative : ∃ x p : ℝ, (wigner (gaussianState (rotated n c 1)) x p).re < 0)
    (cover : ∀ x p : ℝ, (wigner (gaussianState (rotated n c 1)) x p).re < 0 →
      x^2+p^2 ≤ r^2) : 1/2 ≤ r^2 ∧ (r^2 ≤ 31/60 → n=1) := by
  have inside (x p : ℝ) (hn : (wigner (gaussianState (rotated n c 1)) x p).re<0) :
      (x/r)^2+(p/r)^2 ≤ 1 := by
    rw [div_pow,div_pow,←add_div,div_le_one (sq_pos_of_pos hr)]
    exact cover x p hn
  simpa only [sq] using sharp_finite_ellipse n c hc hr le_rfl negative inside

#print axioms sharp_finite_ellipse
#print axioms sharp_finite_disk
#print axioms sharp_bound_of_rotation
#print axioms area_gap_of_rotation
end WignerEllipse
