import Campaign.WignerPairedPhase
import Campaign.GagatsosCoherentParity
import Campaign.WignerL2Continuity

/-! Fourier cancellation in the actual one-mode Wigner parity integral. -/
noncomputable section
namespace GagatsosFourierBound
open MeasureTheory Filter Complex WignerHusimi GagatsosCoherentParity
open WignerPairedPhase WignerSymplecticPlancherel
open scoped ComplexConjugate

def amplitude (f : ℝ→ℂ) (z : ℂ) := A f (z.re,z.im)
def distribution (f : ℝ→ℂ) (z : ℂ) := (wigner f z.re z.im).re

local notation "κ" => (-(Real.pi/2))

theorem amplitude_mem (f : ℝ→ℂ) (hf : MemLp f 2) : MemLp (amplitude f) 2 :=
  (A_memLp f hf).comp_measurePreserving Complex.volume_preserving_equiv_real_prod

private theorem at_pair (f : ℝ→ℂ) (r u : ℂ) :
    pair (amplitude f) κ (u,(2:ℝ) • r-u) =
    A f (u.re,u.im)*conj (A f (mirror r.re r.im (u.re,u.im)))*twist (u.re,u.im) (mirror r.re r.im (u.re,u.im)) := by
  have e : ((2:ℝ) • r-u).re=2*r.re-u.re ∧ ((2:ℝ) • r-u).im=2*r.im-u.im := by simp
  simp only [pair,amplitude,kernel,area,e,mirror,twist,cis]
  congr 3
  push_cast
  ring

theorem phase_section (f : ℝ→ℂ) (hf : MemLp f 2) (r : ℂ) :
    distribution f r = (1/2:ℝ)*∫ u : ℂ, (pair (amplitude f) κ (u,(2:ℝ) • r-u)).re := by
  rw [distribution,coherent_parity f hf]
  have eq := (Complex.volume_preserving_equiv_real_prod).integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding (fun u : Phase =>
      (A f u*conj (A f (mirror r.re r.im u))*twist u (mirror r.re r.im u)).re)
  simp_rw [at_pair]
  change _ = (1/2:ℝ) * (∫ u : ℂ, (A f (u.re,u.im)*conj (A f (mirror r.re r.im (u.re,u.im)))*
     twist (u.re,u.im) (mirror r.re r.im (u.re,u.im))).re)
  change (∫ u : ℂ, (A f (u.re,u.im)*conj (A f (mirror r.re r.im (u.re,u.im)))*twist (u.re,u.im) (mirror r.re r.im (u.re,u.im))).re) = _ at eq
  rw [eq]
  rw [show (∫ u : Phase, (A f u*conj (A f (mirror r.re r.im u))*twist u (mirror r.re r.im u)).re) =
    (∫ u : Phase, A f u*conj (A f (mirror r.re r.im u))*twist u (mirror r.re r.im u)).re from
    integral_re (parity_integrable f hf r.re r.im)]
  simp [Complex.mul_re]

/-- The change of variables from midpoint and one endpoint to the two
independent endpoints has a factor of four in real dimension two. -/
theorem midpoint_mass (g : ℂ × ℂ → ℝ) (hi : Integrable g) :
    Integrable (fun r : ℂ => ∫ u : ℂ, g (u,(2:ℝ) • r-u)) ∧
    (∫ r : ℂ, ∫ u : ℂ, g (u,(2:ℝ) • r-u)) = (1/4:ℝ)*∫ z, g z := by
  let G := fun w : ℂ => ∫ u : ℂ, g (u,w-u)
  have h := ((measurePreserving_prod_sub_swap (volume : Measure ℂ) (volume : Measure ℂ)).integrable_comp hi.1).2 hi
  have int : Integrable G := h.integral_prod_left
  refine ⟨int.comp_smul (by norm_num : (2:ℝ) ≠ 0),?_⟩
  change (∫ r : ℂ, G ((2:ℝ) • r)) = _
  rw [Measure.integral_comp_smul_of_nonneg volume G 2 (hR:=by norm_num)]
  have mass : (∫ w, G w)=∫ z, g z := by
    dsimp [G]
    rw [integral_integral_swap (f:=fun w u : ℂ => g (u,w-u)) h]
    change _ = ∫ z, g z ∂(volume.prod volume)
    rw [integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards with u
    exact integral_sub_right_eq_self (fun v => g (u,v)) u
  rw [mass,Complex.finrank_real_complex]
  norm_num

theorem endpoint_bound (f : ℝ→ℂ) (hf : MemLp f 2) (hi : Integrable (amplitude f)) :
    Integrable (distribution f) ∧
    (∫ r, |distribution f r|) ≤ (1/8:ℝ)*∫ z : ℂ × ℂ, |(pair (amplitude f) κ z).re| := by
  let g := fun z : ℂ × ℂ => |(pair (amplitude f) κ z).re|
  have hg : Integrable g := (integrable_kernel _ _ hi hi κ).re.abs
  obtain ⟨hm,eq⟩ := midpoint_mass g hg
  have dom (r : ℂ) : |distribution f r| ≤ (1/2:ℝ)*∫ u : ℂ, g (u,(2:ℝ) • r-u) := by
    rw [phase_section f hf,abs_mul,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm (fun u : ℂ => (pair (amplitude f) κ (u,(2:ℝ) • r-u)).re)) (by norm_num)
  have sm : AEStronglyMeasurable (distribution f) volume :=
    (Complex.continuous_re.comp ((WignerL2Continuity.continuous_wigner f hf).comp
      (Complex.continuous_re.prodMk Complex.continuous_im))).aestronglyMeasurable
  have iw : Integrable (distribution f) :=
    (hm.const_mul (1/2:ℝ)).mono' sm (ae_of_all _ dom)
  refine ⟨iw,?_⟩
  have ineq := integral_mono iw.abs (hm.const_mul (1/2:ℝ)) dom
  rw [integral_const_mul,eq] at ineq
  exact ineq.trans_eq (by dsimp [g]; ring)

/-- A pure-state L¹ bound from the genuine wave function and the sharp
coherent-amplitude mass inequality in the symmetric-lag coordinates. -/
theorem first_harmonic (f : ℝ→ℂ) (hf : MemLp f 2) (hi : Integrable (amplitude f))
    (lower : 8*(∫ u, ‖amplitude f u‖^2) ≤ (∫ u, ‖amplitude f u‖)^2) :
    (∫ r, |distribution f r|) ≤ (Real.sqrt (5/8)/8)*(∫ u, ‖amplitude f u‖)^2 := by
  have k : κ ≠ 0 := neg_ne_zero.mpr (div_ne_zero Real.pi_ne_zero (by norm_num))
  have hc : Real.pi/|κ|=2 := by rw [abs_neg,abs_of_pos (by positivity)]; field_simp
  have m := WignerPairedPhase.first_harmonic (amplitude f) hi (amplitude_mem f hf) κ k
    (by rw [hc]; linarith)
  exact (endpoint_bound f hf hi).2.trans ((mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ)≤1/8)).trans_eq (by ring))

#print axioms first_harmonic
end GagatsosFourierBound
