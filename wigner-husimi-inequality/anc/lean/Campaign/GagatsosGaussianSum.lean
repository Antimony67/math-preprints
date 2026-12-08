import Campaign.GagatsosFockGaussianMoments
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Basic

/-! Summing two independent circular complex Gaussians doubles their
variance in each mode. We rotate the two copies orthogonally and check
the action on their actual Lebesgue densities. -/
noncomputable section
namespace GagatsosGaussianSum
open MeasureTheory Complex
open scoped ENNReal

private abbrev E := WithLp 2 (ℂ × ℂ)
private abbrev r := Real.sqrt 2
private theorem r2 : r^2=2 := Real.sq_sqrt (by norm_num)
private theorem rn : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
private def mix (z:ℂ × ℂ) : ℂ × ℂ := ((z.1+z.2)/(r:ℂ),(z.1-z.2)/(r:ℂ))
private def rot (z:E) : E := WithLp.toLp 2 (mix z.ofLp)
private theorem mix_invol (z:ℂ × ℂ) : mix (mix z)=z := by
  have sq : (r:ℂ)^2=2 := by exact_mod_cast r2
  apply Prod.ext
  · dsimp [mix]; field_simp [rn]; linear_combination -z.1*sq
  · dsimp [mix]; field_simp [rn]; linear_combination -z.2*sq
private theorem mix_norm (z : ℂ × ℂ) : ‖(mix z).1‖^2+‖(mix z).2‖^2 = ‖z.1‖^2+‖z.2‖^2 := by
  simp only [mix,norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),div_pow,r2,←add_div,
    parallelogram_law_with_norm ℝ]
  ring

private def rotation : E ≃ₗᵢ[ℝ] E where
  toFun := rot
  invFun := rot
  left_inv := fun z => congrArg (WithLp.toLp 2) (mix_invol z.ofLp)
  right_inv := fun z => congrArg (WithLp.toLp 2) (mix_invol z.ofLp)
  map_add' := by
    intro x y
    apply (WithLp.equiv 2 _).injective
    change mix (x.ofLp+y.ofLp) = mix x.ofLp + mix y.ofLp
    apply Prod.ext <;> dsimp [mix] <;> ring
  map_smul' := by intro c x; apply (WithLp.equiv 2 _).injective; apply Prod.ext <;> dsimp [rot,mix] <;> simp [Complex.real_smul] <;> ring
  norm_map' := by
    intro z
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    exact mix_norm z.ofLp

private theorem volume_mix : MeasurePreserving mix volume volume :=
  (WithLp.volume_preserving_ofLp ℂ ℂ).comp (rotation.measurePreserving.comp (WithLp.volume_preserving_toLp ℂ ℂ))

private def density (z : ℂ) := ENNReal.ofReal (Real.exp (-‖z‖^2)/Real.pi)
private theorem gauss_mix :
    MeasurePreserving mix (GagatsosFockGaussianMoments.gauss.prod GagatsosFockGaussianMoments.gauss)
      (GagatsosFockGaussianMoments.gauss.prod GagatsosFockGaussianMoments.gauss) := by
  let D := fun z : ℂ × ℂ => density z.1*density z.2
  have dm : Measurable density := by unfold density; fun_prop
  have p : GagatsosFockGaussianMoments.gauss.prod GagatsosFockGaussianMoments.gauss =
      (volume : Measure (ℂ × ℂ)).withDensity D := prod_withDensity dm dm
  have inv (z : ℂ × ℂ) : D (mix z)=D z := by
    have v := mix_norm z
    dsimp [D,density]
    rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_mul_div_comm,div_mul_div_comm,←Real.exp_add,←Real.exp_add]
    congr 2
    linarith
  rw [p]
  refine ⟨volume_mix.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply volume_mix.measurable hs,withDensity_apply D (volume_mix.measurable hs),withDensity_apply D hs]
  have md : Measurable D := (dm.comp measurable_fst).mul (dm.comp measurable_snd)
  simpa only [inv] using volume_mix.setLIntegral_comp_preimage hs md

private theorem one_preserving :
    MeasurePreserving (fun z : ℂ × ℂ => (z.1+z.2)/(r:ℂ))
      (GagatsosFockGaussianMoments.gauss.prod GagatsosFockGaussianMoments.gauss) GagatsosFockGaussianMoments.gauss :=
  measurePreserving_fst.comp gauss_mix

/-- The distributional identity for all finite sets of complex modes. -/
theorem gaussian_sum {ι : Type*} [Fintype ι] :
    let ν := Measure.pi (fun _ : ι => GagatsosFockGaussianMoments.gauss)
    Measure.map (fun p : (ι→ℂ) × (ι→ℂ) => p.1+p.2) (ν.prod ν) =
      Measure.map (fun z : ι→ℂ => fun i => (Real.sqrt 2:ℂ)*z i) ν := by
  intro ν
  let T := fun p : (ι→ℂ) × (ι→ℂ) => fun i => (p.1 i+p.2 i)/(r:ℂ)
  have h : MeasurePreserving T (ν.prod ν) ν :=
    (measurePreserving_pi _ _ (fun _ : ι => one_preserving)).comp
      (measurePreserving_arrowProdEquivProdArrow ℂ ℂ ι (fun _ => GagatsosFockGaussianMoments.gauss)
       (fun _ => GagatsosFockGaussianMoments.gauss)).symm
  let F := fun z : ι→ℂ => fun i => (r:ℂ)*z i
  have m : Measurable F := by unfold F; fun_prop
  have eq : F ∘ T = fun p : (ι→ℂ) × (ι→ℂ) => p.1+p.2 := by
    funext p i; dsimp [F,T]; field_simp
  rw [←eq,←Measure.map_map m h.measurable,h.map_eq]

#print axioms gaussian_sum
end GagatsosGaussianSum
