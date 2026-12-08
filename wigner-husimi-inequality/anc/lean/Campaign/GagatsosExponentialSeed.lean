import Campaign.GagatsosIntegratedModulus
import Campaign.GagatsosFockGaussianMoments
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The reduced physical Gaussian integrals for opposite vacuum--k-photon
perturbations produce a strict Wigner/Husimi/exponential-energy seed.
The complex Gaussian below has density exp(-|z|²)/π. The factor √2 in
the monomial converts to the physical variance used in the Wigner formula. -/
noncomputable section
namespace GagatsosExponentialSeed
open Filter MeasureTheory Set GagatsosFockGaussianMoments GagatsosIntegratedModulus
open scoped Topology

def amplitude (k : ℕ) (t : ℝ) := coherentMean gauss (xi k) t

def crossMass (k : ℕ) (t : ℝ) := crossMean gauss (xi k) (diagonal k) t

def energyMoment (k : ℕ) (σ t : ℝ) := 1+Real.exp (σ*k)*t^2

/-- Second-order expansion of the genuine coherent-amplitude integral. -/
theorem amplitude_expansion {k : ℕ} (hk : 0<k) :
    Tendsto (fun t : ℝ => (amplitude k t-1)/t^2) (𝓝[>] 0) (𝓝 ((2:ℝ)^k/4)) := by
  have h := coherent_expansion gauss (xi k) (xi_memLp k) (xi_mean hk)
  rw [xi_im_sq hk,show (2:ℝ)^k/2/2=2^k/4 by ring] at h
  exact h

/-- Second-order expansion of the actual Gaussian integral of the
absolute value of the polarized Wigner polynomial. -/
theorem cross_expansion_at_zero {k : ℕ} (hk : 0<k) :
    Tendsto (fun t : ℝ => (crossMass k t-1)/t^2) (𝓝[>] 0) (𝓝 ((2:ℝ)^k-1)) := by
  have h := cross_expansion gauss (xi k) (diagonal k) (xi_memLp k) (diagonal_memLp k)
  rw [xi_im_sq hk,diagonal_mean,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at h
  exact h

theorem area_expansion {k : ℕ} (hk : 0<k) :
    Tendsto (fun t : ℝ => ((amplitude k t)^2-1)/t^2) (𝓝[>] 0) (𝓝 ((2:ℝ)^k/2)) := by
  have h := square_expansion _ _ (amplitude_expansion hk)
  rwa [show 2*((2:ℝ)^k/4)=2^k/2 by ring] at h

/-- Every sufficiently small positive perturbation gives both strict
comparisons for an eligible photon index. -/
theorem strict_seed {k : ℕ} (hk : 2≤k) (σ : ℝ)
    (gap : Real.exp (σ*k)<(2:ℝ)^k/2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), energyMoment k σ t < (amplitude k t)^2 ∧
      (amplitude k t)^2 < crossMass k t := by
  have kp : 0<k := by omega
  have h₁ := (area_expansion kp).eventually_const_lt gap
  have coeff : (2:ℝ)^k/2 < 2^k-1 := by
    have bd := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk
    norm_num at bd
    linarith only [bd]
  have h₂ := (area_expansion kp).eventually_lt (cross_expansion_at_zero kp) coeff
  filter_upwards [self_mem_nhdsWithin,h₁,h₂] with t ht a b
  have t2 : 0<t^2 := sq_pos_of_pos (show 0<t from ht)
  constructor
  · have e := (lt_div_iff₀ t2).mp a
    dsimp only [energyMoment]
    linarith only [e]
  · linarith only [(div_lt_div_iff_of_pos_right t2).mp b]

/-- All exponents below log 2 admit an eligible photon index. -/
theorem eligible_index {σ : ℝ} (hσ : σ<Real.log 2) :
    ∃ k : ℕ, 2≤k ∧ Real.exp (σ*k)<(2:ℝ)^k/2 := by
  have e : Real.exp σ < 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mp hσ
  have r : 1 < 2/Real.exp σ := (one_lt_div (Real.exp_pos σ)).mpr e
  have growth := (tendsto_pow_atTop_atTop_of_one_lt r).eventually_gt_atTop 2
  obtain ⟨k,hk,hg⟩ := ((eventually_ge_atTop (2:ℕ)).and growth).exists
  refine ⟨k,hk,?_⟩
  rw [div_pow] at hg
  have h := (lt_div_iff₀ (pow_pos (Real.exp_pos σ) k)).mp hg
  rw [mul_comm σ (k:ℝ),Real.exp_nat_mul]
  linarith only [h]

/-- Genuine positive finite parameters exist, with perturbation magnitude
as small as prescribed. -/
theorem exponential_witness {σ : ℝ} (hσ : σ<Real.log 2) {η : ℝ} (hη : 0<η) :
    ∃ k : ℕ, ∃ t : ℝ, 2≤k ∧ 0<t ∧ t<η ∧ energyMoment k σ t < (amplitude k t)^2 ∧
      (amplitude k t)^2 < crossMass k t := by
  obtain ⟨k,hk,gap⟩ := eligible_index hσ
  have upper : ∀ᶠ t in 𝓝[>] (0:ℝ), t<η := (eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,htu,hcmp⟩ := (pos.and (upper.and (strict_seed hk σ gap))).exists
  exact ⟨k,t,hk,ht,htu,hcmp⟩

#print axioms amplitude_expansion
#print axioms cross_expansion_at_zero
#print axioms exponential_witness
end GagatsosExponentialSeed
