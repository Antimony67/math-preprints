import Campaign.WignerAbsoluteCosine
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Real-part L¹ mass of an arbitrary complex packet under rapid modulation. -/
noncomputable section
namespace GagatsosOscillatoryPackets
open MeasureTheory Complex Filter Real Set
open scoped FourierTransform Topology RealInnerProductSpace
open WignerAbsoluteCosine

private theorem coeff_sum : Summable (fun n : ℕ => |amplitude n|) := by
  apply Summable.abs
  by_contra hn
  have e := abs_cos_series 0
  simp only [mul_zero,Real.cos_zero,abs_one,mul_one,tsum_eq_zero_of_not_summable hn,
    mul_zero,add_zero] at e
  have h := (eq_div_iff Real.pi_ne_zero).1 e
  linarith [Real.pi_gt_d2]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def cis (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*I)
@[simp] private theorem norm_cis (x : ℝ) : ‖cis x‖=1 := Complex.norm_exp_ofReal_mul_I _
private theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp only [cis,Complex.ofReal_add,add_mul,Complex.exp_add]
private theorem cis_re (x : ℝ) : (cis x).re = Real.cos x := Complex.exp_ofReal_mul_I_re x

private def angle (H : E → ℂ) (w x : E) := (H x).arg-2*π*⟪x,w⟫
private def weight (H : E → ℂ) (n : ℕ) (x : E) : ℂ :=
  (‖H x‖:ℂ)*cis (2*((n:ℝ)+1)*(H x).arg)

private theorem weight_i {H : E→ℂ} (h : Integrable H) (n : ℕ) : Integrable (weight H n) := by
  have hm := h.aemeasurable
  apply h.norm.mono' (by unfold weight cis; fun_prop (disch := aesop))
  exact ae_of_all _ (fun x => by simp [weight])

private theorem harmonic {H : E→ℂ} (h : Integrable H) (n : ℕ) (w : E) :
    (∫ x : E, ‖H x‖*Real.cos (2*((n:ℝ)+1)*angle H w x)) =
      (𝓕 (weight H n) ((2*((n:ℝ)+1)) • w)).re := by
  rw [Real.fourier_eq']
  have int : Integrable (fun x : E => Complex.exp ((-2*π*⟪x,(2*((n:ℝ)+1)) • w⟫ : ℝ)*I) • weight H n x) := by
    apply (weight_i h n).norm.mono' ((show Continuous (fun x : E => Complex.exp ((-2*π*⟪x,(2*((n:ℝ)+1)) • w⟫ : ℝ)*I)) by fun_prop).aestronglyMeasurable.smul (weight_i h n).1)
    exact ae_of_all _ fun x => by
      change ‖Complex.exp ((-2*π*⟪x,(2*((n:ℝ)+1)) • w⟫ : ℝ)*I) • weight H n x‖ ≤ ‖weight H n x‖
      rw [norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]
  refine Eq.trans ?_ (integral_re int)
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,real_inner_smul_right,weight]
  have eq : Complex.exp ((-2*π*(2*((n:ℝ)+1)*⟪x,w⟫):ℝ)*I) *
      ((‖H x‖:ℂ)*cis (2*((n:ℝ)+1)*(H x).arg)) =
      (‖H x‖:ℂ)*cis (2*((n:ℝ)+1)*angle H w x) := by
    change cis _ * ((‖H x‖:ℂ)*cis _) = _
    rw [mul_left_comm,←cis_add]; congr 2; unfold angle; ring
  rw [eq]
  change _ = ((‖H x‖:ℂ)*cis (2*((n:ℝ)+1)*angle H w x)).re
  rw [Complex.re_ofReal_mul,cis_re]

private theorem harmonic_limit {H : E→ℂ} (h : Integrable H) (n : ℕ) :
    Tendsto (fun w : E => ∫ x : E, ‖H x‖*Real.cos (2*((n:ℝ)+1)*angle H w x))
      (cocompact E) (𝓝 0) := by
  simp_rw [harmonic h]
  let k : ℝ := 2*((n:ℝ)+1)
  have hk : k ≠ 0 := by dsimp [k]; positivity
  let U : E ≃ₜ E := Homeomorph.smul (isUnit_iff_ne_zero.mpr hk).unit
  have ht : Tendsto (fun w : E => k • w) (cocompact E) (cocompact E) :=
    U.isClosedEmbedding.tendsto_cocompact
  have four : Tendsto (𝓕 (weight H n)) (cocompact E) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact _
  exact Complex.continuous_re.continuousAt.tendsto.comp (four.comp ht)

private theorem packet_re (z : ℂ) (t : ℝ) :
    |(z*cis t).re| = ‖z‖*|Real.cos (z.arg+t)| := by
  have e : z*cis t=(‖z‖:ℂ)*cis (z.arg+t) := by
    rw [cis_add,←mul_assoc,show (‖z‖:ℂ)*cis z.arg=z from Complex.norm_mul_exp_arg_mul_I z]
  rw [e,Complex.re_ofReal_mul,cis_re,abs_mul,abs_of_nonneg (norm_nonneg _)]

/-- Rapid linear modulations of an integrable complex packet retain the fraction
2/π of the packet mass on taking the absolute value of the real part. -/
theorem modulated_real_mass (H : E → ℂ) (h : Integrable H) :
    Tendsto (fun w : E => ∫ x : E, |(H x*cis (-2*π*⟪x,w⟫)).re|)
      (cocompact E) (𝓝 ((2/π)*∫ x : E, ‖H x‖)) := by
  let G (w : E) (n : ℕ) (x : E) :=
    amplitude n*(‖H x‖*Real.cos (2*((n:ℝ)+1)*angle H w x))
  have hm := h.aemeasurable
  have bound (w : E) (n : ℕ) (x : E) : ‖G w n x‖ ≤ |amplitude n| *‖H x‖ := by
    dsimp [G]; simp only [abs_mul,abs_norm]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))
      (abs_nonneg _)
  have ig (w : E) (n : ℕ) : Integrable (G w n) :=
    (h.norm.const_mul |amplitude n|).mono' (by apply AEMeasurable.aestronglyMeasurable; dsimp [G,angle]; fun_prop (disch := aesop))
      (ae_of_all _ (bound w n))
  have bg (w : E) (n : ℕ) : (∫ x : E, ‖G w n x‖) ≤ |amplitude n| *(∫ x : E, ‖H x‖) := by
    simpa only [integral_const_mul] using
      integral_mono (ig w n).norm (h.norm.const_mul |amplitude n|) (bound w n)
  have sum (w : E) := (coeff_sum.mul_right (∫ x : E, ‖H x‖)).of_nonneg_of_le
    (fun n => integral_nonneg (fun _ => norm_nonneg (G w n _))) (bg w)
  have ma (w : E) : AEMeasurable (angle H w) volume := by unfold angle; fun_prop
  have integ (w : E) : Integrable (fun x : E => ‖H x‖*|Real.cos (angle H w x)|) := by
    apply h.norm.mono' (h.norm.1.mul ((continuous_abs.comp Real.continuous_cos).measurable.comp_aemeasurable (ma w)).aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      change abs (‖H x‖ * abs (Real.cos (angle H w x))) ≤ ‖H x‖
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  have eq (w x : E) : (∑' n : ℕ, G w n x) =
      (‖H x‖*|Real.cos (angle H w x)|-(2/π)*‖H x‖)/2 := by
    calc
      _ = ‖H x‖*∑' n : ℕ, amplitude n*Real.cos (2*((n:ℝ)+1)*angle H w x) := by
        rw [←tsum_mul_left]; apply tsum_congr; intro n; dsimp [G]; ring
      _ = _ := by rw [abs_cos_series]; ring
  have four (w : E) : (∫ x : E, |(H x*cis (-2*π*⟪x,w⟫)).re|) =
      (2/π)*(∫ x : E, ‖H x‖)+2*∑' n : ℕ, ∫ x : E, G w n x := by
    have e := integral_tsum_of_summable_integral_norm (ig w) (sum w)
    simp_rw [eq] at e
    rw [integral_div,integral_sub (integ w) (h.norm.const_mul _),integral_const_mul] at e
    simp_rw [packet_re]
    have a (x : E) : (H x).arg+ -2*π*⟪x,w⟫=angle H w x := by unfold angle; ring
    simp_rw [a]
    linarith
  have limit (n : ℕ) : Tendsto (fun w : E => ∫ x : E, G w n x) (cocompact E) (𝓝 0) := by
    simp only [G,integral_const_mul]
    simpa only [mul_zero] using (harmonic_limit h n).const_mul (amplitude n)
  have sums := tendsto_tsum_of_dominated_convergence (coeff_sum.mul_right (∫ x : E, ‖H x‖)) limit
    (Eventually.of_forall (fun w n => (norm_integral_le_integral_norm _).trans (bg w n)))
  simp only [tsum_zero] at sums
  simp_rw [four]
  simpa only [mul_zero,add_zero] using (sums.const_mul 2).const_add ((2/π)*∫ x : E, ‖H x‖)

end GagatsosOscillatoryPackets
