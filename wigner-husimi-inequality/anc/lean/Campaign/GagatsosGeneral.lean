import Campaign.GagatsosFourierBound
import Campaign.GagatsosWehrl
import Campaign.WignerPairedHarmonics

/-! Improved Wigner--Husimi constants for arbitrary square-integrable pure
wave functions whose coherent amplitude is integrable. -/
noncomputable section
namespace GagatsosGeneral
open MeasureTheory Complex GagatsosCoherentParity GagatsosFourierBound

theorem amplitude_integrable (f : ℝ→ℂ) (h : Integrable (A f)) : Integrable (amplitude f) :=
  (volume_preserving_equiv_real_prod.integrable_comp h.1).mpr h

theorem mass_integral (f : ℝ→ℂ) : (∫ u, ‖amplitude f u‖) = ∫ u, ‖A f u‖ :=
  volume_preserving_equiv_real_prod.integral_comp measurableEquivRealProd.measurableEmbedding
    (fun u : Phase => ‖A f u‖)

theorem square_integral (f : ℝ→ℂ) : (∫ u, ‖amplitude f u‖^2) = ∫ u, ‖A f u‖^2 :=
  volume_preserving_equiv_real_prod.integral_comp measurableEquivRealProd.measurableEmbedding
    (fun u : Phase => ‖A f u‖^2)

theorem mass_lower (f : ℝ→ℂ) (hf : MemLp f 2) (hi : Integrable (A f)) :
    8*(∫ u, ‖amplitude f u‖^2) ≤ (∫ u, ‖amplitude f u‖)^2 := by
  rw [square_integral,mass_integral]
  exact GagatsosWehrl.coherent_lower f hf hi

/-- No assumptions on phase, energy, Fock cutoff, or pointwise positivity. -/
theorem pure_first (f : ℝ→ℂ) (hf : MemLp f 2) (hi : Integrable (A f)) :
    Integrable (distribution f) ∧
    (∫ z, |distribution f z|) ≤ (Real.sqrt (5/8)/8)*(∫ z, ‖A f z‖)^2 := by
  have hm := amplitude_integrable f hi
  refine ⟨(endpoint_bound f hf hm).1,?_⟩
  rw [←mass_integral]
  exact GagatsosFourierBound.first_harmonic f hf hm (mass_lower f hf hi)

/-- All Fourier harmonics give a stronger affine estimate. The second term
scales with the unnormalized wave-function mass. -/
theorem pure_affine (f : ℝ→ℂ) (hf : MemLp f 2) (hi : Integrable (A f)) :
    (∫ z, |distribution f z|) ≤ (1/(4*Real.pi))*(∫ z, ‖A f z‖)^2+
      (2*(2*Real.log 2-1)/Real.pi)*(∫ x, ‖f x‖^2) := by
  have hm := amplitude_integrable f hi
  let k : ℝ := -(Real.pi/2)
  have hk : k≠0 := neg_ne_zero.mpr (div_ne_zero Real.pi_ne_zero (by norm_num))
  have hc : Real.pi/|k|=2 := by dsimp [k]; rw [abs_neg,abs_of_pos (by positivity)]; field_simp
  have h := WignerPairedHarmonics.absolute_real _ hm (amplitude_mem f hf) k hk
  rw [hc,square_integral,A_mass f hf,mass_integral] at h
  apply (endpoint_bound f hf hm).2.trans
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤1/8)).trans_eq (by ring)

/-- Positive coefficient of the additive mass term. -/
theorem correction_nonneg : 0 ≤ 2*Real.log 2-1 := by
  rw [← WignerHarmonicConstant.coefficient_sum.tsum_eq]
  apply tsum_nonneg
  intro n
  have : 0 < 4*((n:ℝ)+1)^2-1 := by nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
  positivity

/-- The universal multiplier in the physical normalization is
2*(1+2*log 2)/pi times the proposed sharp constant. -/
theorem pure_universal (f : ℝ→ℂ) (hf : MemLp f 2) (hi : Integrable (A f)) :
    (∫ z, |distribution f z|) ≤ ((1+2*Real.log 2)/(8*Real.pi))*(∫ z, ‖A f z‖)^2 := by
  have m := GagatsosWehrl.coherent_lower f hf hi
  rw [A_mass f hf] at m
  have c : 0 ≤ 2*(2*Real.log 2-1)/Real.pi := div_nonneg (mul_nonneg (by norm_num) correction_nonneg) Real.pi_pos.le
  have u : (∫ x, ‖f x‖^2) ≤ (∫ z, ‖A f z‖)^2/16 := by linarith
  apply (pure_affine f hf hi).trans
  calc
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left u c) _
    _ = _ := by ring

#print axioms pure_affine
#print axioms pure_universal
#print axioms pure_first
end GagatsosGeneral
