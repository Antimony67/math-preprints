import Campaign.WignerPairedPhase
import Campaign.WignerAbsoluteCosine
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! All integer harmonics of the actual relative phase of a planar
coherent amplitude, with the missing magnitude at zero filled continuously. -/
noncomputable section
namespace WignerPairedHarmonics
open MeasureTheory Complex WignerPairedPhase WignerSymplecticPlancherel
open scoped ComplexConjugate

/-- Multiplies a phase angle by N while retaining the original modulus. -/
def phasePower (N : ℕ) (z : ℂ) : ℂ := (‖z‖:ℂ)*(z/(‖z‖:ℂ))^N

private theorem measurable_power (N : ℕ) : Measurable (phasePower N) := by unfold phasePower; fun_prop

@[simp] private theorem norm_power (N : ℕ) (z : ℂ) : ‖phasePower N z‖=‖z‖ := by
  by_cases h : z=0
  · simp [phasePower,h]
  simp [phasePower,norm_ne_zero_iff.mpr h]

private theorem power_mul (N : ℕ) (w z : ℂ) : phasePower N (w*z)=phasePower N w*phasePower N z := by
  simp only [phasePower,norm_mul,Complex.ofReal_mul,div_eq_mul_inv,mul_inv_rev,mul_pow]
  ring

private theorem power_conj (N : ℕ) (z : ℂ) : phasePower N (conj z)=conj (phasePower N z) := by
  simp [phasePower]

private theorem power_kernel (N : ℕ) (k : ℝ) (u v : ℂ) : phasePower N (kernel k u v)=kernel (N*k) u v := by
  rw [phasePower,norm_kernel,Complex.ofReal_one,div_one,one_mul,kernel,kernel,← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private theorem re_power (N : ℕ) (z : ℂ) : (phasePower N z).re=‖z‖*Real.cos ((N:ℝ)*z.arg) := by
  by_cases hz : z=0
  · simp [phasePower,hz]
  have n : (‖z‖:ℂ)≠0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have eq : z/(‖z‖:ℂ)=Complex.exp (z.arg*I) := by
    apply (div_eq_iff n).2
    rw [mul_comm,Complex.norm_mul_exp_arg_mul_I]
  rw [phasePower,eq,← Complex.exp_nat_mul,Complex.re_ofReal_mul]
  rw [show (N:ℂ)*((z.arg:ℂ)*I)=(((N:ℝ)*z.arg:ℝ):ℂ)*I by push_cast; ring,Complex.exp_ofReal_mul_I_re]

private theorem power_pair (N : ℕ) (A : ℂ→ℂ) (k : ℝ) (z : ℂ × ℂ) :
    phasePower N (pair A k z)=pair (fun u => phasePower N (A u)) (N*k) z := by
  simp only [pair,power_mul,power_conj,power_kernel]

/-- Signed cosine moment of order 2j for the actual pair; no divisibility or
nonvanishing condition on the amplitude is needed. -/
theorem harmonic (A : ℂ→ℂ) (h₁ : Integrable A) (h₂ : MemLp A 2) (k : ℝ) (hk : k≠0) (n : ℕ) :
    |∫ z : ℂ × ℂ, ‖pair A k z‖ * Real.cos (2*((n:ℝ)+1)*(pair A k z).arg)| ≤
      ((Real.pi/|k|)*(∫ u : ℂ, ‖A u‖^2))/((n:ℝ)+1) := by
  let N := 2*(n+1)
  let f := fun u => phasePower N (A u)
  have hm : AEStronglyMeasurable f volume := ((measurable_power _).comp_aemeasurable h₁.aemeasurable).aestronglyMeasurable
  have hi : Integrable f := h₁.norm.mono' hm (ae_of_all _ fun u => by simp [f])
  have hl : MemLp f 2 := h₂.norm.mono' hm (ae_of_all _ fun u => by simp [f])
  have hN : (N:ℝ) = 2*((n:ℝ)+1) := by simp [N]
  have hk' : (N:ℝ)*k ≠ 0 := mul_ne_zero (by rw [hN]; positivity) hk
  have hpn : Integrable (pair f (N*k)) := integrable_kernel f f hi hi _
  have re (z : ℂ × ℂ) : ‖pair A k z‖ * Real.cos (2*((n:ℝ)+1)*(pair A k z).arg) = (pair f (N*k) z).re := by
    rw [←hN,←re_power,power_pair]
  simp_rw [re]
  have er : (∫ z : ℂ × ℂ, (pair f (N*k) z).re) = (∫ z : ℂ × ℂ, pair f (N*k) z).re := integral_re hpn
  rw [er]
  apply (Complex.abs_re_le_norm _).trans
  change ‖∫ z : ℂ × ℂ, f z.1*conj (f z.2)*kernel (N*k) z.1 z.2 ∂volume.prod volume‖ ≤ _
  rw [integral_prod _ (integrable_kernel f f hi hi _)]
  have bound := quadratic_abs f hi hl ((N:ℝ)*k) hk'
  change ‖∫ u : ℂ, ∫ v : ℂ, f u*conj (f v)*kernel (N*k) u v‖ ≤ _ at bound ⊢
  calc
    _ ≤ (2*Real.pi/|(N:ℝ)*k|)*(∫ u : ℂ, ‖A u‖^2) := by simpa only [f,norm_power] using bound
    _ = _ := by
      rw [abs_mul,hN,abs_of_pos (by positivity : 0<2*((n:ℝ)+1))]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

/-- Fourier control of every phase harmonic, directly in the true unnormalized
paired amplitude and product Lebesgue measure. -/
theorem absolute_real (A : ℂ→ℂ) (h₁ : Integrable A) (h₂ : MemLp A 2) (k : ℝ) (hk : k≠0) :
    (∫ z : ℂ × ℂ, |(pair A k z).re|) ≤ (2/Real.pi)*(∫ u : ℂ, ‖A u‖)^2 +
      (4/Real.pi)*(Real.pi/|k|)*(∫ u : ℂ, ‖A u‖^2)*(2*Real.log 2-1) := by
  have hi : Integrable (pair A k) := integrable_kernel A A h₁ h₁ k
  have h := WignerAbsoluteCosine.weighted_abs_cos volume (fun z => ‖pair A k z‖)
    (fun z => (pair A k z).arg) hi.norm (fun _ => norm_nonneg _)
    (Complex.measurable_arg.comp_aemeasurable hi.aemeasurable) _ (harmonic A h₁ h₂ k hk)
  have e (z : ℂ × ℂ) : ‖pair A k z‖ * |Real.cos (pair A k z).arg| = |(pair A k z).re| := by
    rw [←Complex.norm_mul_cos_arg,abs_mul,abs_of_nonneg (norm_nonneg _)]
  simp_rw [e] at h
  rw [pair_mass] at h
  exact h.trans_eq (by ring)

end WignerPairedHarmonics
