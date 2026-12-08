import Campaign.GagatsosFourierBound
import Campaign.WignerPostselection

/-! Pointwise convergence of the physical observables of countable wavefunction ensembles.
Weights are included in the wavefunctions, so the squared masses add. -/
noncomputable section
namespace GagatsosSpectralFields
open MeasureTheory Complex GagatsosCoherentParity GagatsosFourierBound WignerHusimi

abbrev energy (f : ℝ → ℂ) := ∫ x : ℝ, ‖f x‖^2

theorem window_energy (a k : ℝ) : energy (window a k) = 1 := by
  have eq (x : ℝ) : ‖window a k x‖^2 = Real.exp (-Real.pi*(x-a)^2) := by
    simp [window,Complex.norm_exp,←Real.exp_nat_mul,-Complex.ofReal_pow]
    ring
  unfold energy
  simp_rw [eq]
  rw [integral_sub_right_eq_self (fun x : ℝ => Real.exp (-Real.pi*x^2)) a,
    integral_gaussian]
  simp [Real.pi_ne_zero]

theorem amplitude_sq_le (f : ℝ → ℂ) (hf : MemLp f 2) (z : ℂ) :
    ‖amplitude f z‖^2 ≤ energy f := by
  have h := WignerPostselection.cauchy_sq hf (window_memLp z.re z.im)
  change ‖O f (z.re,z.im)‖^2 ≤ energy f * energy (window z.re z.im) at h
  simpa only [window_energy,mul_one,amplitude,A,norm_mul,cis_norm,one_mul] using h

variable (f : ℕ → ℝ → ℂ)
def intensity (z : ℂ) : ℝ := ∑' n, ‖amplitude (f n) z‖^2
def envelope (z : ℂ) : ℝ := Real.sqrt (intensity f z)
def mixedWigner (z : ℂ) : ℝ := ∑' n, distribution (f n) z

theorem summable_intensity (hf : ∀ n, MemLp (f n) 2)
    (h : Summable (fun n => energy (f n))) (z : ℂ) :
    Summable (fun n => ‖amplitude (f n) z‖^2) :=
  h.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => amplitude_sq_le _ (hf n) z)

theorem summable_abs_wigner (hf : ∀ n, MemLp (f n) 2)
    (h : Summable (fun n => energy (f n))) (z : ℂ) :
    Summable (fun n => |distribution (f n) z|) :=
  (h.mul_left 2).of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun n => (Complex.abs_re_le_norm _).trans (wigner_norm_le (f n) (hf n) z.re z.im))

theorem summable_wigner (hf : ∀ n, MemLp (f n) 2)
    (h : Summable (fun n => energy (f n))) (z : ℂ) :
    Summable (fun n => distribution (f n) z) :=
  summable_abs_iff.mp (summable_abs_wigner f hf h z)

theorem envelope_band (hf : ∀ n, MemLp (f n) 2)
    (h : Summable (fun n => energy (f n))) (s : Finset ℕ) (z : ℂ) :
    ∑ n ∈ s, ‖amplitude (f n) z‖^2 ≤ envelope f z^2 := by
  rw [envelope,Real.sq_sqrt (show 0 ≤ intensity f z from tsum_nonneg (fun n => sq_nonneg _))]
  exact (summable_intensity f hf h z).sum_le_tsum s (fun n _ => sq_nonneg _)

theorem measurable_intensity (hf : ∀ n, MemLp (f n) 2) : Measurable (intensity f) := by
  apply Measurable.tsum
  intro n
  change Measurable (fun z : ℂ => ‖cis (Real.pi*z.re*z.im/2) * O (f n) (z.re,z.im)‖^2)
  exact ((show Measurable (fun z : ℂ => cis (Real.pi*z.re*z.im/2)) by unfold cis; fun_prop).mul
    ((measurable_O _ (hf n)).comp (Complex.measurable_re.prodMk Complex.measurable_im))).norm.pow_const _

theorem measurable_envelope (hf : ∀ n, MemLp (f n) 2) : Measurable (envelope f) :=
  Real.continuous_sqrt.measurable.comp (measurable_intensity f hf)

theorem measurable_mixedWigner (hf : ∀ n, MemLp (f n) 2) : Measurable (mixedWigner f) := by
  apply Measurable.tsum
  intro n
  exact (Complex.continuous_re.comp ((WignerL2Continuity.continuous_wigner (f n) (hf n)).comp
    (Complex.continuous_re.prodMk Complex.continuous_im))).measurable

/-- A finite measured coherent L¹ objective controls each component, including
components of zero weight. -/
theorem integrable_component (hf : ∀ n, MemLp (f n) 2)
    (h : Summable (fun n => energy (f n))) (hG : Integrable (envelope f)) (n : ℕ) :
    Integrable (amplitude (f n)) := by
  apply hG.mono' (amplitude_mem _ (hf n)).aestronglyMeasurable
  filter_upwards with z
  have hb := envelope_band f hf h {n} z
  simp only [Finset.sum_singleton] at hb
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hb

/-- With total mass one, both physical series converge absolutely at every point.
The hypothesis also works when expressed as an ordinary summed real number. -/
theorem pointwise_fields (hf : ∀ n, MemLp (f n) 2) (h : (∑' n, energy (f n))=1)
    (z : ℂ) : Summable (fun n => ‖amplitude (f n) z‖^2) ∧
      Summable (fun n => |distribution (f n) z|) := by
  have hs : Summable (fun n => energy (f n)) := by
    by_contra hn
    rw [tsum_eq_zero_of_not_summable hn] at h
    norm_num at h
  exact ⟨summable_intensity f hf hs z,summable_abs_wigner f hf hs z⟩

end GagatsosSpectralFields
