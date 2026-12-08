import Campaign.WignerRealPhase
import Campaign.WignerSymplecticPlancherel

/-! Phase cancellation for two copies of a planar coherent amplitude.
The doubling operation converts the first phase harmonic to a scaled
symplectic Fourier quadratic form with the exact Plancherel norm. -/
noncomputable section
namespace WignerPairedPhase
open MeasureTheory Complex
open WignerRealPhase WignerSymplecticPlancherel
open scoped ComplexConjugate

def pair (A : ℂ→ℂ) (k : ℝ) (z : ℂ × ℂ) := A z.1*conj (A z.2)*kernel k z.1 z.2

theorem pair_norm (A : ℂ→ℂ) (k : ℝ) (z : ℂ × ℂ) :
    ‖pair A k z‖=‖A z.1‖*‖A z.2‖ := by simp [pair]

theorem pair_mass (A : ℂ→ℂ) (k : ℝ) :
    (∫ z : ℂ × ℂ, ‖pair A k z‖)=(∫ u, ‖A u‖)^2 := by
  simp_rw [pair_norm]
  rw [sq]
  exact integral_prod_mul (μ:=volume) (ν:=volume) (fun u : ℂ => ‖A u‖) (fun u : ℂ => ‖A u‖)

theorem doubled_pair (A : ℂ→ℂ) (k : ℝ) (z : ℂ × ℂ) :
    doubled (pair A k z) = pair (fun u => doubled (A u)) (2*k) z := by
  simp only [pair,doubled_mul,doubled_star,doubled_unit (norm_kernel _ _ _)]
  unfold kernel
  rw [sq,←Complex.exp_add]
  congr 3
  push_cast
  ring

theorem doubled_integral (A : ℂ→ℂ) (h₁ : Integrable A) (h₂ : MemLp A 2) (k : ℝ) (hk : k≠0) :
    ‖∫ z : ℂ × ℂ, doubled (pair A k z)‖ ≤ (Real.pi/|k|)*(∫ u, ‖A u‖^2) := by
  let h := fun u => doubled (A u)
  have hm : AEStronglyMeasurable h volume :=
    (measurable_doubled.comp_aemeasurable h₁.aemeasurable).aestronglyMeasurable
  have hi : Integrable h := h₁.norm.mono' hm (ae_of_all _ fun u => by simp [h])
  have h₂' : MemLp h 2 := h₂.norm.mono' hm (ae_of_all _ fun u => by simp [h])
  simp_rw [doubled_pair]
  change ‖∫ z : ℂ × ℂ, h z.1*conj (h z.2)*kernel (2*k) z.1 z.2 ∂volume.prod volume‖ ≤ _
  rw [integral_prod _ (integrable_kernel h h hi hi (2*k))]
  have b := quadratic_abs h hi h₂' (2*k) (mul_ne_zero (by norm_num) hk)
  change ‖∫ u : ℂ, ∫ v : ℂ, h u*conj (h v)*kernel (2*k) u v‖ ≤ _ at b ⊢
  simp only [h,norm_doubled,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at b ⊢
  convert b using 2
  ring

theorem first_harmonic (A : ℂ→ℂ) (h₁ : Integrable A) (h₂ : MemLp A 2) (k : ℝ) (hk : k≠0)
    (mass : (Real.pi/|k|)*(∫ u, ‖A u‖^2) ≤ (∫ u, ‖A u‖)^2/4) :
    (∫ z : ℂ × ℂ, |(pair A k z).re|) ≤ Real.sqrt (5/8)*(∫ u, ‖A u‖)^2 := by
  rw [←pair_mass A k]
  apply first_harmonic_bound (pair A k) (integrable_kernel A A h₁ h₁ k)
  rw [pair_mass]
  exact (Complex.re_le_norm _).trans ((doubled_integral A h₁ h₂ k hk).trans mass)

#print axioms doubled_integral
#print axioms first_harmonic
end WignerPairedPhase
