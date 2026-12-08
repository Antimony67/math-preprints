import Campaign.WignerFourierTail
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Analyticity along affine frequency lines for a Fourier transform of
an exponentially decreasing signal in any finite-dimensional real Hilbert space. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology RealInnerProductSpace FourierTransform
namespace WignerMultiFourierLines

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem norm_exp_integrable {d : ℝ} (hd : 0<d) :
    Integrable (fun x : E => Real.exp (-d*‖x‖)) := by
  rw [integrable_fun_norm_addHaar (f := fun r => Real.exp (-d*r)) volume]
  let n := Module.finrank ℝ E - 1
  have hn : -1 < (n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  simpa [n] using integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n:ℝ))
    (p := 1) (b := d) hn zero_lt_one hd

private def K (ℓ : E → ℝ) (f : E → ℂ) (z : ℂ) (t : E) := f t * Complex.exp (z*ℓ t)

private def L (ℓ : E → ℝ) (f : E → ℂ) (z : ℂ) := ∫ t : E, K ℓ f z t

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem exp_bound {ℓ : E → ℝ} (hℓ : ∀ t, |ℓ t| ≤ ‖t‖) {f : E → ℂ} {M d : ℝ} (hM : 0≤M)
    (bd : ∀ t, ‖f t‖ ≤ M*Real.exp (-d*‖t‖)) (z : ℂ) (t : E) :
    ‖K ℓ f z t‖ ≤ M*Real.exp ((-d+|z.re|)*‖t‖) := by
  have h : z.re*ℓ t ≤ |z.re| * ‖t‖ :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact hℓ t)
  simp only [K,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  calc
    _ ≤ (M*Real.exp (-d*‖t‖))*Real.exp (|z.re| * ‖t‖) :=
      mul_le_mul (bd t) (Real.exp_le_exp.mpr h) (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [mul_assoc,←Real.exp_add]; congr 2; ring

private theorem holomorphic {ℓ : E → ℝ} (hℓm : Measurable ℓ) (hℓ : ∀ t, |ℓ t| ≤ ‖t‖) {f : E → ℂ} (hm : Measurable f) {M d : ℝ}
    (hM : 0≤M) (hd : 0<d) (bd : ∀ t, ‖f t‖ ≤ M*Real.exp (-d*‖t‖))
    (z₀ : ℂ) (hz : |z₀.re| < d/4) : DifferentiableAt ℂ (L ℓ f) z₀ := by
  have dp : 0 < d/4 := by positivity
  have ab (z : ℂ) (hz' : z ∈ Metric.ball z₀ (d/4)) : |z.re| < d/2 := by
    have h := Complex.abs_re_le_norm (z-z₀)
    rw [Metric.mem_ball,dist_eq_norm] at hz'
    rw [Complex.sub_re] at h
    have := abs_add_le (z.re-z₀.re) z₀.re
    rw [sub_add_cancel] at this
    linarith
  have small (z : ℂ) (hz' : |z.re| < d/2) (t : E) : ‖K ℓ f z t‖ ≤ M*Real.exp ((-d/2)*‖t‖) := by
    apply (exp_bound hℓ hM bd z t).trans
    apply mul_le_mul_of_nonneg_left _ hM
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have ki : Integrable (K ℓ f z₀) := by
    apply ((norm_exp_integrable (E:=E) (half_pos hd)).const_mul M).mono' (by unfold K; fun_prop)
    filter_upwards with t
    simpa only [neg_div] using small z₀ (by linarith) t
  have di := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E))
    (F := K ℓ f) (F' := fun z (t : E) => K ℓ f z t * ℓ t)
    (bound := fun t => (M/(d/4))*Real.exp (-(d/4)*‖t‖))
    (Metric.ball_mem_nhds z₀ dp)
  apply HasDerivAt.differentiableAt (f' := ∫ t : E, K ℓ f z₀ t * ℓ t)
  apply (di _ ki _ _ ((norm_exp_integrable (E:=E) dp).const_mul _) _).2
  · exact .of_forall fun z => by unfold K; fun_prop
  · unfold K; fun_prop
  · filter_upwards with t z hz'
    have ht : |ℓ t| ≤ Real.exp (d/4*‖t‖)/(d/4) := by
      apply (hℓ t).trans
      apply (le_div_iff₀ dp).mpr
      linarith [Real.add_one_le_exp (d/4*‖t‖)]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ (M*Real.exp ((-d/2)*‖t‖))*(Real.exp (d/4*‖t‖)/(d/4)) :=
        mul_le_mul (small z (ab z hz') t) ht (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [show -(d/4)*‖t‖=(-d/2)*‖t‖+d/4*‖t‖ by ring,Real.exp_add]
        ring
  · filter_upwards with t z hz'
    unfold K
    convert ((hasDerivAt_id z).mul_const (ℓ t:ℂ)).cexp.const_mul (f t) using 1
    · simp
    · simp; ring

/-- Analytic continuation in the real line parameter. It is enough to
consider directions of norm at most one because the ray may be rescaled. -/
theorem fourier_line_analytic {f : E → ℂ} (hm : Measurable f) {M d : ℝ}
    (hM : 0≤M) (hd : 0<d) (bd : ∀ t, ‖f t‖ ≤ M*Real.exp (-d*‖t‖))
    (p v : E) (hv : ‖v‖≤1) (r : ℝ) :
    AnalyticAt ℝ (fun s : ℝ => 𝓕 f (p+s • v)) r := by
  let ℓ (t : E) := ⟪t,v⟫
  let g (t : E) := WignerHusimi.phase t p * f t
  let w (s : ℝ) := ((-2*Real.pi*s:ℝ):ℂ)*I
  have hℓm : Measurable ℓ := by unfold ℓ; fun_prop
  have hℓ (t : E) : |ℓ t| ≤ ‖t‖ :=
    (abs_real_inner_le_norm t v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hgm : Measurable g := by unfold g WignerHusimi.phase; fun_prop
  have hgb (t : E) : ‖g t‖ ≤ M*Real.exp (-d*‖t‖) := by
    change ‖Complex.exp (((-2*Real.pi*⟪t,p⟫:ℝ):ℂ)*I)*f t‖ ≤ _
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact bd t
  have eq (s : ℝ) : 𝓕 f (p+s • v) = L ℓ g (w s) := by
    rw [Real.fourier_eq',L]
    apply integral_congr_ae
    filter_upwards with t
    simp only [K,g,WignerHusimi.phase,w,ℓ,smul_eq_mul,inner_add_right,real_inner_smul_right]
    rw [mul_right_comm _ (f t),←Complex.exp_add]
    congr 2
    push_cast
    ring
  let U := {z : ℂ | |z.re| < d/4}
  have op : IsOpen U := isOpen_lt Complex.continuous_re.abs continuous_const
  have hol : DifferentiableOn ℂ (L ℓ g) U :=
    fun z hz => (holomorphic hℓm hℓ hgm hM hd hgb z hz).differentiableWithinAt
  have hw : w r ∈ U := by
    change |(((-2*Real.pi*r:ℝ):ℂ)*I).re| < d/4
    simp [Complex.mul_re]; positivity
  have ha := hol.analyticAt (op.mem_nhds hw)
  simp_rw [eq]
  have rat : AnalyticAt ℝ (fun x : ℝ => -2*Real.pi*x) r := by fun_prop
  exact ha.restrictScalars.comp (((Complex.ofRealCLM.analyticAt _).comp rat).mul analyticAt_const)

end WignerMultiFourierLines
