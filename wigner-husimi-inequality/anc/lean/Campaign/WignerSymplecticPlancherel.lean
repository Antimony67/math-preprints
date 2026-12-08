import Campaign.WignerHusimiMass
import Campaign.WignerPostselection
import Mathlib.Analysis.Complex.Isometry
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Sharp Plancherel norm of the planar symplectic oscillatory kernel with
Lebesgue measure and angular frequency k. -/
noncomputable section
namespace WignerSymplecticPlancherel
open MeasureTheory Complex Filter WignerPostselection
open scoped FourierTransform RealInnerProductSpace ComplexConjugate

/-- The standard signed area on the real plane in complex coordinates. -/
def area (u v : ℂ) : ℝ := u.re*v.im-u.im*v.re

def kernel (k : ℝ) (u v : ℂ) : ℂ := exp (((k*area u v:ℝ):ℂ)*I)

private def J : ℂ ≃ₗᵢ[ℝ] ℂ := rotation ⟨I,by simp [Submonoid.unitSphere]⟩

private lemma symp_inner (u v : ℂ) : ⟪v,J u⟫ = area u v := by
  change ⟪v,I*u⟫ = _
  rw [real_inner_eq_re_inner (𝕜:=ℂ)]
  simp [area,RCLike.inner_apply]
  ring

@[simp] theorem norm_kernel (k : ℝ) (u v : ℂ) : ‖kernel k u v‖=1 := Complex.norm_exp_ofReal_mul_I _

private theorem section_eq (g : ℂ→ℂ) (k : ℝ) (u : ℂ) :
    (∫ v : ℂ, conj (g v)*kernel k u v) = 𝓕 (star g) ((-k/(2*Real.pi)) • J u) := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with v
  simp only [kernel,real_inner_smul_right,symp_inner,smul_eq_mul,Pi.star_apply,Complex.star_def]
  rw [mul_comm]
  congr 2
  push_cast
  field_simp

private theorem integrable_star' (g : ℂ → ℂ) (hg : Integrable g) : Integrable (star g) := by
  apply hg.norm.mono' hg.aestronglyMeasurable.star
  exact ae_of_all _ (fun z => by simp)

/-- Absolute integrability of the actual double integral. -/
theorem integrable_kernel (f g : ℂ→ℂ) (hf : Integrable f) (hg : Integrable g) (k : ℝ) :
    Integrable (fun uv : ℂ × ℂ => f uv.1*conj (g uv.2)*kernel k uv.1 uv.2) := by
  have h := hf.mul_prod (integrable_star' g hg)
  have c : Continuous (fun uv : ℂ × ℂ => kernel k uv.1 uv.2) := by unfold kernel area; fun_prop
  apply h.norm.mono' (h.aestronglyMeasurable.mul c.aestronglyMeasurable)
  filter_upwards with uv
  simp only [Pi.mul_apply,norm_mul,norm_kernel,mul_one,le_refl]

set_option maxHeartbeats 950000 in
/-- L² mass of the true oscillatory one-variable section. -/
theorem section_mass (g : ℂ→ℂ) (h₁ : Integrable g) (h₂ : MemLp g 2) (k : ℝ) (hk : k ≠ 0) :
    let T := fun u : ℂ => ∫ v : ℂ, conj (g v)*kernel k u v
    MemLp T 2 ∧ mass T = (2*Real.pi/|k|)^2*mass g := by
  let r := -k/(2*Real.pi)
  have hr : r≠0 := div_ne_zero (neg_ne_zero.mpr hk) (by positivity)
  let F := 𝓕 (star g)
  have pl := WignerHusimi.fourier_square_mass (star g) (integrable_star' g h₁) h₂.star
  have hi : Integrable (fun z : ℂ => ‖F (r • z)‖^2) := pl.1.comp_smul hr
  have hi' := (J.measurePreserving.integrable_comp hi.aestronglyMeasurable).2 hi
  have cf : Continuous F := VectorFourier.fourierIntegral_continuous (L:=innerₗ ℂ) Real.continuous_fourierChar
    (show Continuous (fun z : ℂ × ℂ => ⟪z.1,z.2⟫) by fun_prop) (integrable_star' g h₁)
  simp only [section_eq]
  change MemLp (fun u : ℂ => F (r • J u)) 2 ∧ mass (fun u : ℂ => F (r • J u)) = _
  constructor
  · have c : Continuous (fun u : ℂ => r • J u) := J.continuous.const_smul r
    have q : Continuous (fun u : ℂ => F (r • J u)) := cf.comp c
    exact (memLp_two_iff_integrable_sq_norm q.aestronglyMeasurable).mpr hi' 
  unfold mass
  have rot := J.measurePreserving.integral_comp J.toHomeomorph.measurableEmbedding (fun z : ℂ => ‖F (r • z)‖^2)
  rw [rot,Measure.integral_comp_smul volume (fun z : ℂ => ‖F z‖^2) r,Complex.finrank_real_complex,smul_eq_mul]
  change _ * (∫ z : ℂ, ‖𝓕 (star g) z‖^2) = _
  rw [pl.2]
  simp only [Pi.star_apply,norm_star]
  congr 1
  rw [abs_inv,abs_pow,sq_abs]
  dsimp [r]
  field_simp
  ring_nf
  exact sq_abs k

/-- Polarized two-dimensional symplectic Fourier inequality, in squared form. -/
theorem bilinear (f g : ℂ → ℂ) (hf : MemLp f 2) (hg₁ : Integrable g) (hg₂ : MemLp g 2)
    (k : ℝ) (hk : k≠0) :
    ‖∫ u : ℂ, ∫ v : ℂ, f u*conj (g v)*kernel k u v‖^2 ≤ (2*Real.pi/|k|)^2 * mass f * mass g := by
  let T := fun u : ℂ => ∫ v : ℂ, conj (g v)*kernel k u v
  obtain ⟨hT,hm⟩ := section_mass g hg₁ hg₂ k hk
  have b := cauchy_sq hf hT
  have factor (u : ℂ) : (∫ v : ℂ, f u*conj (g v)*kernel k u v) = f u*T u := by
    simp only [T,mul_assoc,integral_const_mul]
  simp_rw [factor]
  change mass T = _ at hm
  change ‖∫ u : ℂ, f u*T u‖^2 ≤ mass f*mass T at b
  rw [hm] at b
  convert b using 1; ring

/-- Standard planar Lebesgue measure, one state, and either sign of frequency. -/
theorem quadratic_abs (h : ℂ → ℂ) (h₁ : Integrable h) (h₂ : MemLp h 2) (k : ℝ) (hk : k≠0) :
    ‖∫ u : ℂ, ∫ v : ℂ, h u*conj (h v)*exp (((k*(u.re*v.im-u.im*v.re):ℝ):ℂ)*I)‖ ≤
      (2*Real.pi/|k|)*(∫ y : ℂ, ‖h y‖^2) := by
  have hs := bilinear h h h₂ h₁ h₂ k hk
  have hm : 0≤mass h := integral_nonneg fun _ => sq_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) hm)).mp
  calc
    _ ≤ (2*Real.pi/|k|)^2*mass h*mass h := hs
    _ = _ := by unfold mass; ring

theorem quadratic (h : ℂ → ℂ) (h₁ : Integrable h) (h₂ : MemLp h 2) (k : ℝ) (hk : 0<k) :
    ‖∫ u : ℂ, ∫ v : ℂ, h u*conj (h v)*exp (((k*(u.re*v.im-u.im*v.re):ℝ):ℂ)*I)‖ ≤
      (2*Real.pi/k)*(∫ y : ℂ, ‖h y‖^2) := by
  simpa only [abs_of_pos hk] using quadratic_abs h h₁ h₂ k hk.ne'

end WignerSymplecticPlancherel
