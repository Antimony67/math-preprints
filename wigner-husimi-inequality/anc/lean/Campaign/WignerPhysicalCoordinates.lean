import Campaign.WignerSharpPolynomial
import Campaign.WignerHusimi
import Mathlib.Tactic.Linarith

/-! Rescaling between the physical Wigner integral (ℏ = 1) and the
symmetric-lag Fourier coordinates used for general L² representatives. -/
noncomputable section
namespace WignerPhysicalCoordinates
open MeasureTheory Complex WignerExtremizer
open scoped FourierTransform

theorem fourier_coordinates (f : ℝ → ℂ) (q p : ℝ) :
    wigner f q p = (1/(Real.pi:ℂ))*WignerHusimi.wigner f q (p/Real.pi) := by
  rw [wigner,WignerHusimi.wigner,Real.fourier_eq']
  apply congrArg (fun v : ℂ => (1/(Real.pi:ℂ))*v)
  apply integral_congr_ae
  filter_upwards with t
  simp only [RCLike.inner_apply,conj_trivial, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_ofNat,smul_eq_mul]
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have eq : -(2:ℂ) * Real.pi*((p:ℂ)/Real.pi*t)*I = -2*p*t*I := by field_simp
  rw [eq]
  ring

theorem congr_ae {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) (q p : ℝ) :
    wigner f q p = wigner g q p := by
  rw [fourier_coordinates,fourier_coordinates,WignerHusimi.wigner_congr_ae h]

theorem negative_equiv (f : ℝ → ℂ) (q k : ℝ) :
    (wigner f q (Real.pi*k)).re<0 ↔ (WignerHusimi.wigner f q k).re<0 := by
  rw [fourier_coordinates, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  rw [show (1/(Real.pi:ℂ)) = Complex.ofReal (1/Real.pi) by push_cast; rfl]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact (mul_neg_iff).trans (by simp [Real.pi_pos,Real.pi_pos.not_gt])

theorem bounded_negative (f : ℝ → ℂ) (xC pC r : ℝ) (hr : 0<r)
    (cover : ∀ x p : ℝ, (wigner f x p).re < 0 → (x-xC)^2+(p-pC)^2≤r^2) :
    Bornology.IsBounded {z : ℝ × ℝ | (WignerHusimi.wigner f z.1 z.2).re < 0} := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨max (r+|xC|) ((r+|pC|)/Real.pi),?_⟩
  rintro ⟨x,k⟩ hz
  have h := cover x (Real.pi*k) ((negative_equiv f x k).mpr hz)
  have hx : |x-xC|≤r := by
    apply (sq_le_sq₀ (abs_nonneg _) hr.le).mp
    rw [sq_abs]; nlinarith only [h,sq_nonneg (Real.pi*k-pC)]
  have hk : |Real.pi*k-pC|≤r := by
    apply (sq_le_sq₀ (abs_nonneg _) hr.le).mp
    rw [sq_abs]; nlinarith only [h,sq_nonneg (x-xC)]
  have add (v w : ℝ) (a : |v-w|≤r) : |v|≤ r+|w| := by
    have h' := abs_add_le (v-w) w
    rw [sub_add_cancel] at h'; linarith
  change max |x| |k| ≤ _
  apply max_le
  · exact (add x xC hx).trans (le_max_left _ _)
  · have a := add (Real.pi*k) pC hk
    rw [abs_mul,abs_of_pos Real.pi_pos] at a
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith

#print axioms fourier_coordinates
#print axioms bounded_negative
end WignerPhysicalCoordinates
