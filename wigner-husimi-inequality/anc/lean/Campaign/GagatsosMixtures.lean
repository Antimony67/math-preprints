import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Countable spectral mixtures for sharp or affine Wigner--Husimi bounds.
The weights are absorbed into the state vectors. Thus their coherent
intensities and Wigner distributions add, and their total mass is one. -/
noncomputable section
namespace GagatsosMixtures
open MeasureTheory Finset Filter
open scoped ENNReal

/-- Integrated Euclidean triangle inequality for countably many coherent
amplitude components, under a square-summed pointwise envelope. -/
theorem amplitude_sums (a : ℕ → ℂ → ℝ) (ha : ∀ n, Integrable (a n)) (G : ℂ→ℝ)
    (hg : Integrable G) (gp : ∀ x, 0≤G x)
    (band : ∀ (s : Finset ℕ) x, ∑ i ∈ s,(a i x)^2 ≤ (G x)^2) :
    Summable (fun i => (∫ x, a i x)^2) ∧ ∑' i, (∫ x, a i x)^2 ≤ (∫ x, G x)^2 := by
  have finite (s : Finset ℕ) : ∑ i ∈ s, (∫ x, a i x)^2 ≤ (∫ x, G x)^2 := by
    let K := fun i (z : ℂ × ℂ) => a i z.1*a i z.2
    have hi (i : ℕ) : Integrable (K i) := (ha i).mul_prod (ha i)
    have mass (i : ℕ) : (∫ x, a i x)^2 = ∫ z : ℂ × ℂ, K i z := by
      rw [sq]
      exact (integral_prod_mul (μ:=volume) (ν:=volume) (a i) (a i)).symm
    have cmp (z : ℂ × ℂ) : ∑ i ∈ s, K i z ≤ G z.1 * G z.2 := by
      apply (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => a i z.1) (fun i => a i z.2)).trans
      apply mul_le_mul (Real.sqrt_le_iff.mpr ⟨gp _,band s _⟩) (Real.sqrt_le_iff.mpr ⟨gp _,band s _⟩)
        (Real.sqrt_nonneg _) (gp _)
    simp_rw [mass]
    rw [←integral_finsetSum s (fun i _ => hi i)]
    exact (integral_mono (integrable_finsetSum s (fun i _ => hi i)) (hg.mul_prod hg) cmp).trans_eq
      ((integral_prod_mul (μ:=volume) (ν:=volume) G G).trans (sq (∫ x, G x)).symm)
  exact ⟨summable_of_sum_le (fun i => sq_nonneg _) finite,
    Real.tsum_le_of_sum_le (fun i => sq_nonneg _) finite⟩

/-- Countable pure-state bounds pass to an actual summed distribution;
both integrability and the affine constants are preserved. -/
theorem mixture (w a : ℕ → ℂ → ℝ) (hw : ∀ n, Integrable (w n)) (ha : ∀ n, Integrable (a n))
    (W G : ℂ → ℝ) (hm : AEStronglyMeasurable W volume)
    (value : ∀ᵐ x : ℂ, W x=∑' i,w i x) (hg : Integrable G) (gp : ∀ x, 0≤G x)
    (band : ∀ (s : Finset ℕ) x, ∑ i ∈ s,(a i x)^2 ≤ (G x)^2)
    (mass : ℕ→ℝ) (total : HasSum mass 1)
    (K C : ℝ) (hK : 0≤K)
    (pure : ∀ n, (∫ x, |w n x|) ≤ K*(∫ x, a n x)^2+C*mass n) :
    Integrable W ∧ (∫ x, |W x|) ≤ K*(∫ x, G x)^2+C := by
  obtain ⟨sA,bA⟩ := amplitude_sums a ha G hg gp band
  have bd := (sA.mul_left K).add (total.summable.mul_left C)
  have non (n : ℕ) : 0 ≤ ∫ x, |w n x| := integral_nonneg fun _ => abs_nonneg _
  have sw : Summable (fun n => ∫ x,|w n x|) := bd.of_nonneg_of_le non pure
  have massw (n : ℕ) : (∫⁻ x, ‖w n x‖ₑ) = ENNReal.ofReal (∫ x,|w n x|) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hw n).abs (ae_of_all _ fun x => abs_nonneg _)]
    simp only [← Real.norm_eq_abs,ofReal_norm]
  have bound : (∫⁻ x, ‖W x‖ₑ) ≤ ENNReal.ofReal (∑' i,∫ x, |w i x|) := by
    rw [ENNReal.ofReal_tsum_of_nonneg non sw,←funext massw,← lintegral_tsum (fun i => (hw i).1.enorm)]
    apply lintegral_mono_ae
    filter_upwards [value] with x hx
    rw [hx]
    exact enorm_tsum_le_tsum_enorm
  have iw : Integrable W := ⟨hm,bound.trans_lt ENNReal.ofReal_lt_top⟩
  have real_bound : (∫ x, |W x|) ≤ ∑' i,∫ x, |w i x| := by
    apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg non)).mp
    rw [ofReal_integral_eq_lintegral_ofReal iw.abs (ae_of_all _ fun x => abs_nonneg _)]
    simpa only [← Real.norm_eq_abs,ofReal_norm] using bound
  refine ⟨iw,real_bound.trans ((sw.tsum_le_tsum pure bd).trans ?_)⟩
  rw [Summable.tsum_add (sA.mul_left K) (total.summable.mul_left C),tsum_mul_left,tsum_mul_left,
    total.tsum_eq,mul_one]
  exact add_le_add_left (mul_le_mul_of_nonneg_left bA hK) C

#print axioms mixture
end GagatsosMixtures
