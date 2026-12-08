import Campaign.GagatsosSpectralBound
import Campaign.GagatsosPhysical

/-! The general affine and homogeneous Wigner–Husimi estimates for
countable ensembles in physical position and momentum coordinates (ℏ=1).
The mixture weights are absorbed into the wavefunctions. -/
noncomputable section
namespace GagatsosPhysicalMixture
open MeasureTheory Complex GagatsosCoherentParity GagatsosPhysical GagatsosVacuumOne

private abbrev s := Real.sqrt Real.pi
private abbrev c := Real.sqrt (2*Real.pi)
private theorem spos : 0<s := Real.sqrt_pos.mpr Real.pi_pos
private theorem cpos : 0<c := Real.sqrt_pos.mpr (by positivity)
private theorem csq : c^2=2*Real.pi := Real.sq_sqrt (by positivity)
private abbrev e : ℂ ≃ᵐ Phase := Complex.measurableEquivRealProd
private abbrev family (ψ : ℕ→ℝ→ℂ) := fun n => signal (ψ n)

def mixedWigner (ψ : ℕ→ℝ→ℂ) (u : Phase) : ℝ :=
  ∑' n, (WignerExtremizer.wigner (ψ n) u.1 u.2).re

def envelope (ψ : ℕ→ℝ→ℂ) (u : Phase) : ℝ :=
  Real.sqrt (∑' n, Q (ψ n) u.1 u.2)

def area (ψ : ℕ→ℝ→ℂ) : ℝ := (∫ u : Phase, envelope ψ u)^2/(8*Real.pi)

private theorem component_W (f : ℝ→ℂ) (u : Phase) :
    (WignerExtremizer.wigner f (s*u.1) (s*u.2)).re =
      Real.pi⁻¹ * GagatsosFourierBound.distribution (signal f) (e.symm u) := by
  rw [wigner_scaling]
  rw [show 1/(Real.pi:ℂ)=(Real.pi⁻¹:ℝ) by simp [one_div],Complex.re_ofReal_mul]
  rfl

private theorem component_Q (f : ℝ→ℂ) (u : Phase) :
    ‖GagatsosFourierBound.amplitude (signal f) (e.symm u)‖^2 = (2*Real.pi)*Q f (s*u.1) (s*u.2) := by
  cases u with | mk a k =>
    change ‖A (signal f) (a,k)‖^2=_
    have h := husimi_scaling f (a,k)
    change ‖A (signal f) (a,k)‖=c*Real.sqrt (Q f (s*a) (s*k)) at h
    rw [h,mul_pow,csq,Real.sq_sqrt]
    exact div_nonneg (sq_nonneg _) (by positivity)

private theorem scale_W (ψ : ℕ→ℝ→ℂ) (u : Phase) :
    mixedWigner ψ (s • u) = Real.pi⁻¹ * GagatsosSpectralFields.mixedWigner (family ψ) (e.symm u) := by
  rw [mixedWigner,GagatsosSpectralFields.mixedWigner,←tsum_mul_left]
  apply tsum_congr
  intro n
  exact component_W (ψ n) u

private theorem scale_G (ψ : ℕ→ℝ→ℂ) (u : Phase) :
    GagatsosSpectralFields.envelope (family ψ) (e.symm u) = c*envelope ψ (s • u) := by
  rw [GagatsosSpectralFields.envelope,GagatsosSpectralFields.intensity,envelope]
  simp_rw [family,component_Q,tsum_mul_left,Real.sqrt_mul (show 0≤2*Real.pi by positivity)]
  rfl

private theorem scaled_integral (F : Phase→ℝ) :
    (∫ u : Phase, F (s • u)) = Real.pi⁻¹ * ∫ u, F u := by
  rw [Measure.integral_comp_smul_of_nonneg volume F s (hR:=spos.le)]
  simp [Module.finrank_prod,Real.sq_sqrt Real.pi_pos.le,smul_eq_mul]

private theorem G_integral (ψ : ℕ→ℝ→ℂ) :
    (∫ z : ℂ, GagatsosSpectralFields.envelope (family ψ) z) =
      (c/Real.pi)*(∫ u : Phase,envelope ψ u) := by
  have h := Complex.volume_preserving_equiv_real_prod.symm.integral_comp e.symm.measurableEmbedding
    (GagatsosSpectralFields.envelope (family ψ))
  change (∫ u : Phase,GagatsosSpectralFields.envelope (family ψ) (e.symm u))=_ at h
  rw [←h]
  simp_rw [scale_G]
  rw [integral_const_mul,scaled_integral]
  ring

private theorem W_integral (ψ : ℕ→ℝ→ℂ) :
    (∫ z : ℂ, |GagatsosSpectralFields.mixedWigner (family ψ) z|) =
      ∫ u : Phase, |mixedWigner ψ u| := by
  have h := Complex.volume_preserving_equiv_real_prod.symm.integral_comp e.symm.measurableEmbedding
    (fun z => |GagatsosSpectralFields.mixedWigner (family ψ) z|)
  change (∫ u : Phase, |GagatsosSpectralFields.mixedWigner (family ψ) (e.symm u)|)=_ at h
  have k := scaled_integral (fun u:Phase => |mixedWigner ψ u|)
  simp only [scale_W,abs_mul,abs_of_pos (inv_pos.mpr Real.pi_pos),integral_const_mul,h] at k
  exact mul_left_cancel₀ (inv_ne_zero Real.pi_ne_zero) k

private theorem G_integrable (ψ : ℕ→ℝ→ℂ) (hf : ∀ n, MemLp (ψ n) 2) (hg : Integrable (envelope ψ)) :
    Integrable (GagatsosSpectralFields.envelope (family ψ)) := by
  have h := Complex.volume_preserving_equiv_real_prod.symm.integrable_comp
    (GagatsosSpectralFields.measurable_envelope (family ψ) (fun n => signal_memLp _ (hf n))).aestronglyMeasurable
  apply h.mp
  change Integrable (fun u : Phase => GagatsosSpectralFields.envelope (family ψ) (e.symm u))
  simp_rw [scale_G]
  exact (hg.comp_smul spos.ne').const_mul _

private theorem W_integrable (ψ : ℕ→ℝ→ℂ) (hw : Integrable (GagatsosSpectralFields.mixedWigner (family ψ))) :
    Integrable (mixedWigner ψ) := by
  have h := (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp hw.1).mpr hw
  have scaled : Integrable (fun u : Phase => mixedWigner ψ (s • u)) := by
    simp_rw [scale_W]
    exact h.const_mul _
  have hinv := scaled.comp_smul (inv_ne_zero spos.ne')
  convert hinv using 1
  funext u
  change mixedWigner ψ u = mixedWigner ψ (s • (s⁻¹ • u))
  rw [smul_smul,mul_inv_cancel₀ spos.ne',one_smul]

variable (ψ : ℕ→ℝ→ℂ) (hf : ∀ n, MemLp (ψ n) 2)
  (ht : HasSum (fun n => ∫ t : ℝ, ‖ψ n t‖^2) 1) (hg : Integrable (envelope ψ))

include ht in
private theorem energy_total :
    HasSum (fun n => GagatsosSpectralFields.energy (family ψ n)) 1 := by
  simpa only [family,GagatsosSpectralFields.energy,signal_mass] using ht

include hf ht in
/-- The physical Husimi intensities and physical real Wigner values are
absolutely summable at every point, independently of the Husimi integral. -/
theorem pointwise_fields (u : Phase) :
    Summable (fun n => Q (ψ n) u.1 u.2) ∧
      Summable (fun n => |(WignerExtremizer.wigner (ψ n) u.1 u.2).re|) := by
  let v := s⁻¹ • u
  have eq : s • v=u := by dsimp [v]; rw [smul_smul,mul_inv_cancel₀ spos.ne',one_smul]
  have hp := GagatsosSpectralFields.pointwise_fields (family ψ) (fun n => signal_memLp _ (hf n))
    (energy_total ψ ht).tsum_eq (e.symm v)
  have q (n : ℕ) : ‖GagatsosFourierBound.amplitude (family ψ n) (e.symm v)‖^2 = 2*Real.pi*Q (ψ n) u.1 u.2 := by
    rw [←eq]; exact component_Q (ψ n) v
  have w (n : ℕ) : |(WignerExtremizer.wigner (ψ n) u.1 u.2).re| =
      Real.pi⁻¹*|GagatsosFourierBound.distribution (family ψ n) (e.symm v)| := by
    rw [←eq,←abs_of_pos (inv_pos.mpr Real.pi_pos),←abs_mul]
    exact congrArg abs (component_W (ψ n) v)
  have Qsum := hp.1.mul_left (2*Real.pi)⁻¹
  have Wsum := hp.2.mul_left Real.pi⁻¹
  constructor
  · simpa only [q,←mul_assoc,inv_mul_cancel₀ (by positivity : (2:ℝ)*Real.pi≠0),one_mul] using Qsum
  · simpa only [w] using Wsum

include hf ht hg

/-- Affine physical Wigner–Husimi estimate for a normalized countable
ensemble of arbitrary square-integrable signals with finite Husimi objective. -/
theorem spectral_affine :
    Integrable (mixedWigner ψ) ∧
    (∫ u : Phase, |mixedWigner ψ u|) ≤ (4/Real.pi)*area ψ+2*(2*Real.log 2-1)/Real.pi := by
  obtain ⟨hi,h⟩ := GagatsosSpectralBound.spectral_affine (family ψ) (fun n => signal_memLp _ (hf n))
    (energy_total ψ ht) (G_integrable ψ hf hg)
  refine ⟨W_integrable ψ hi,?_⟩
  rw [W_integral,G_integral,mul_pow,div_pow,csq] at h
  apply h.trans_eq
  unfold area
  field_simp
  ring

/-- The improvement by a universal factor also holds for every such
ensemble with countably many nonzero weights. -/
theorem spectral_universal :
    (∫ u : Phase, |mixedWigner ψ u|) ≤ (2*(1+2*Real.log 2)/Real.pi)*area ψ := by
  have h := GagatsosSpectralBound.spectral_universal (family ψ) (fun n => signal_memLp _ (hf n))
    (energy_total ψ ht) (G_integrable ψ hf hg)
  rw [W_integral,G_integral,mul_pow,div_pow,csq] at h
  apply h.trans_eq
  unfold area
  field_simp

#print axioms spectral_affine
#print axioms spectral_universal
end GagatsosPhysicalMixture
