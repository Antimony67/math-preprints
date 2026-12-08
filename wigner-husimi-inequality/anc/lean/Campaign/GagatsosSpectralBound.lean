import Campaign.GagatsosGeneral
import Campaign.GagatsosMixtures
import Campaign.GagatsosSpectralFields

/-! The sharp phase correction is preserved for countably many
wave-function components of a spectral mixture. The coefficients are
absorbed into the vectors, so the sum of their L² masses is one. -/
noncomputable section
namespace GagatsosSpectralBound
open MeasureTheory Filter GagatsosFourierBound GagatsosGeneral

open GagatsosSpectralFields

variable (f : ℕ→ℝ→ℂ) (hf : ∀ i, MemLp (f i) 2)
  (normed : HasSum (fun i => energy (f i)) 1) (hg : Integrable (envelope f))
include hf normed hg

private theorem component_input (i : ℕ) : Integrable (GagatsosCoherentParity.A (f i)) :=
  (Complex.volume_preserving_equiv_real_prod.integrable_comp
    (GagatsosCoherentParity.A_memLp _ (hf i)).aestronglyMeasurable).mp
      (integrable_component f hf normed.summable hg i)

private theorem transfer (K C : ℝ) (hK : 0≤K)
    (bounds : ∀ i, (∫ x, |distribution (f i) x|) ≤ K*(∫ z, ‖GagatsosCoherentParity.A (f i) z‖)^2+
      C * energy (f i)) :
    Integrable (mixedWigner f) ∧
      (∫ z, |mixedWigner f z|) ≤ K*(∫ z, envelope f z)^2+C := by
  have hi := integrable_component f hf normed.summable hg
  apply GagatsosMixtures.mixture (fun i => distribution (f i)) (fun i z => ‖amplitude (f i) z‖)
    (fun i => (endpoint_bound _ (hf i) (hi i)).1) (fun i => (hi i).norm)
    (mixedWigner f) (envelope f) (measurable_mixedWigner f hf).aestronglyMeasurable
    (ae_of_all _ fun _ => rfl) hg (fun _ => Real.sqrt_nonneg _) (envelope_band f hf normed.summable)
    _ normed K C hK
  intro i
  rw [mass_integral]
  exact bounds i

/-- Affine bound for all countable spectral mixtures; no rank or energy cutoff. -/
theorem spectral_affine :
    Integrable (mixedWigner f) ∧
    (∫ z, |mixedWigner f z|) ≤ (1/(4*Real.pi))*(∫ z, envelope f z)^2+
      2*(2*Real.log 2-1)/Real.pi := by
  apply transfer f hf normed hg _ _ (by positivity)
  exact fun i => pure_affine _ (hf _) (component_input f hf normed hg i)

/-- Uniform improvement in the Wigner--Husimi comparison for spectral sums. -/
theorem spectral_universal :
    (∫ z, |mixedWigner f z|) ≤ ((1+2*Real.log 2)/(8*Real.pi))*(∫ z, envelope f z)^2 := by
  have h := transfer f hf normed hg ((1+2*Real.log 2)/(8*Real.pi)) 0
    (by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity)
    (fun i => by simpa only [zero_mul,add_zero] using
      pure_universal _ (hf _) (component_input f hf normed hg i))
  simpa only [add_zero] using h.2

#print axioms spectral_affine
#print axioms spectral_universal
end GagatsosSpectralBound
