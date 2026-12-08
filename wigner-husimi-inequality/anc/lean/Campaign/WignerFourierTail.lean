import Campaign.WignerBargmann
import Campaign.WignerLogTail
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! An exponentially decaying signal has a real-analytic Fourier transform.
Vanishing on a nonempty open frequency interval forces all frequencies to vanish. -/
noncomputable section
namespace WignerFourierTail
open Complex MeasureTheory Set Filter
open scoped Topology FourierTransform

theorem abs_exp_integrable {d : ℝ} (hd : 0<d) :
    Integrable (fun t : ℝ => Real.exp (-d*|t|)) := by
  have h₁ := integrableOn_exp_mul_Iic hd 0
  have h₂ := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0
  apply integrableOn_univ.mp
  rw [←Iic_union_Ioi (a := (0:ℝ))]
  apply IntegrableOn.union
  · apply h₁.congr_fun _ measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (show x≤0 from hx)]
  · apply h₂.congr_fun _ measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (show 0<x from hx)]

private def K (f : ℝ → ℂ) (z : ℂ) (t : ℝ) := f t * Complex.exp (z*t)

private def L (f : ℝ → ℂ) (z : ℂ) := ∫ t : ℝ, K f z t

private theorem exp_bound {f : ℝ → ℂ} {M d : ℝ} (hM : 0≤M)
    (bd : ∀ t, ‖f t‖ ≤ M*Real.exp (-d*|t|)) (z : ℂ) (t : ℝ) :
    ‖K f z t‖ ≤ M*Real.exp ((-d+|z.re|)*|t|) := by
  have h : z.re*t ≤ |z.re| * |t| := by rw [←abs_mul]; exact le_abs_self _
  simp only [K,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]
  calc
    _ ≤ (M*Real.exp (-d*|t|))*Real.exp (|z.re| * |t|) :=
      mul_le_mul (bd t) (Real.exp_le_exp.mpr h) (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [mul_assoc,←Real.exp_add]; congr 2; ring

private theorem holomorphic {f : ℝ → ℂ} (hm : Measurable f) {M d : ℝ}
    (hM : 0≤M) (hd : 0<d) (bd : ∀ t, ‖f t‖ ≤ M*Real.exp (-d*|t|))
    (z₀ : ℂ) (hz : |z₀.re| < d/4) : DifferentiableAt ℂ (L f) z₀ := by
  have dp : 0 < d/4 := by positivity
  have ab (z : ℂ) (hz' : z ∈ Metric.ball z₀ (d/4)) : |z.re| < d/2 := by
    have h := Complex.abs_re_le_norm (z-z₀)
    rw [Metric.mem_ball,dist_eq_norm] at hz'
    rw [Complex.sub_re] at h
    have := abs_add_le (z.re-z₀.re) z₀.re
    rw [sub_add_cancel] at this
    linarith
  have small (z : ℂ) (hz' : |z.re| < d/2) (t : ℝ) : ‖K f z t‖ ≤ M*Real.exp ((-d/2)*|t|) := by
    apply (exp_bound hM bd z t).trans
    apply mul_le_mul_of_nonneg_left _ hM
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have ki : Integrable (K f z₀) := by
    apply ((abs_exp_integrable (half_pos hd)).const_mul M).mono' (by unfold K; fun_prop)
    filter_upwards with t
    simpa only [neg_div] using small z₀ (by linarith) t
  have di := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure ℝ))
    (F := K f) (F' := fun z (t : ℝ) => K f z t * t)
    (bound := fun t => (M/(d/4))*Real.exp (-(d/4)*|t|))
    (Metric.ball_mem_nhds z₀ dp)
  apply HasDerivAt.differentiableAt (f' := ∫ t : ℝ, K f z₀ t * t)
  apply (di _ ki _ _ ((abs_exp_integrable dp).const_mul _) _).2
  · exact .of_forall fun z => by unfold K; fun_prop
  · unfold K; fun_prop
  · filter_upwards with t z hz'
    have ht : |t| ≤ Real.exp (d/4*|t|)/(d/4) := by
      apply (le_div_iff₀ dp).mpr
      linarith [Real.add_one_le_exp (d/4*|t|)]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ (M*Real.exp ((-d/2)*|t|))*(Real.exp (d/4*|t|)/(d/4)) :=
        mul_le_mul (small z (ab z hz') t) ht (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [show -(d/4)*|t|=(-d/2)*|t|+d/4*|t| by ring,Real.exp_add]
        ring
  · filter_upwards with t z hz'
    unfold K
    convert ((hasDerivAt_id z).mul_const (t:ℂ)).cexp.const_mul (f t) using 1
    · simp
    · simp; ring

theorem fourier_analytic {f : ℝ → ℂ} (hm : Measurable f) {M d : ℝ}
    (hM : 0≤M) (hd : 0<d) (bd : ∀ t, ‖f t‖ ≤ M*Real.exp (-d*|t|)) (p : ℝ) :
    AnalyticAt ℝ (𝓕 f) p := by
  let v := fun x : ℝ => ((-2*Real.pi*x:ℝ):ℂ)*I
  have eq : (𝓕 f) = (fun x : ℝ => L f (v x)) := by
    funext x
    rw [Real.fourier_eq',L]
    apply integral_congr_ae
    filter_upwards with t
    simp only [K,v,RCLike.inner_apply,conj_trivial,ofReal_mul,ofReal_neg,ofReal_ofNat,
      smul_eq_mul]
    ring_nf
  let U := {z : ℂ | |z.re| < d/4}
  have op : IsOpen U := isOpen_lt Complex.continuous_re.abs continuous_const
  have hol : DifferentiableOn ℂ (L f) U :=
    fun z hz => (holomorphic hm hM hd bd z hz).differentiableWithinAt
  have hv : v p ∈ U := by
    change |(((-2*Real.pi*p:ℝ):ℂ)*I).re| < d/4
    simp [Complex.mul_re]; positivity
  have ha := hol.analyticAt (op.mem_nhds hv)
  rw [eq]
  have rat : AnalyticAt ℝ (fun x : ℝ => -2*Real.pi*x) p := by fun_prop
  have cast := (Complex.ofRealCLM.analyticAt _).comp rat
  exact ha.restrictScalars.comp (cast.mul analyticAt_const)

theorem fourier_zero_of_local {f : ℝ → ℂ} (hm : Measurable f) {M d p : ℝ}
    (hM : 0≤M) (hd : 0<d) (bd : ∀ t, ‖f t‖ ≤ M*Real.exp (-d*|t|))
    (vanish : (𝓕 f) =ᶠ[𝓝 p] fun _ => 0) : 𝓕 f = 0 := by
  funext x
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun x _ => fourier_analytic hm hM hd bd x) (fun _ _ => analyticAt_const)
    isPreconnected_univ (mem_univ p) vanish
  exact mem_univ _

open scoped ComplexOrder
open WignerLogTail

private theorem extend_tail_on {f : ℝ → ℂ} {s : Set ℝ} {K a L : ℝ}
    (hK : ∀ t, ‖f t‖ ≤ K) (hL : 0<L)
    (h : ∀ t ∈ s, L ≤ dist t a → ‖f t‖ ≤ ‖f a‖*Real.exp (-Real.log 2*dist t a/L)) :
    ∃ M d : ℝ, 0≤M ∧ 0<d ∧ ∀ t ∈ s, ‖f t‖ ≤ M*Real.exp (-d*|t|) := by
  let d := Real.log 2/L
  have hd : 0<d := div_pos (Real.log_pos (by norm_num)) hL
  let M := K*Real.exp (d*(|a|+L))
  have hK0 := (norm_nonneg (f a)).trans (hK a)
  refine ⟨M,d,mul_nonneg hK0 (Real.exp_pos _).le,hd,?_⟩
  intro t ht
  have distbound : |t| ≤ dist t a + |a| := by
    have := abs_add_le (t-a) a
    simpa [Real.dist_eq] using this
  have hm : M*Real.exp (-d*|t|) = K*Real.exp (d*(|a|+L)-d*|t|) := by
    dsimp [M]; rw [mul_assoc,←Real.exp_add]; ring_nf
  rw [hm]
  by_cases far : L≤dist t a
  · apply (h t ht far).trans
    apply mul_le_mul (hK a) _ (Real.exp_pos _).le hK0
    apply Real.exp_le_exp.mpr
    rw [show -Real.log 2*dist t a/L = -d*dist t a by dsimp [d]; ring]
    nlinarith only [mul_le_mul_of_nonneg_left distbound hd.le,mul_pos hd hL]
  · have h0 : 0≤d*(|a|+L)-d*|t| := by
      have := (not_le.mp far).le
      nlinarith only [mul_le_mul_of_nonneg_left distbound hd.le,mul_le_mul_of_nonneg_left this hd.le]
    exact (hK t).trans (le_mul_of_one_le_right hK0 (Real.one_le_exp_iff.mpr h0))

/-- Uniform exponential decay on the line, starting with positivity of the
actual Fourier sections outside a bounded range of positions. -/
theorem exponential_bound_of_wigner {f : ℝ → ℂ} (hf : Continuous f) (h₂ : MemLp f 2)
    (hC : Tendsto f (cocompact ℝ) (𝓝 0))
    (hi : Integrable (fun z : ℝ × ℝ => 𝓕 (correlation f z.1) z.2) (volume.prod volume))
    (R : ℝ) (_hR : 0≤R)
    (positive : ∀ q : ℝ, R < |q| → ∀ᵐ p ∂volume, 0 ≤ 𝓕 (correlation f q) p) :
    ∃ M d : ℝ, 0≤M ∧ 0<d ∧ ∀ t, ‖f t‖ ≤ M * Real.exp (-d*|t|) := by
  let F : ZeroAtInftyContinuousMap ℝ ℂ := ⟨⟨f,hf⟩,hC⟩
  obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp F.isBounded_range
  have hk (t : ℝ) : ‖f t‖ ≤ K := hK _ ⟨t,rfl⟩
  have hC' : Tendsto (fun t => ‖f t‖) (cocompact ℝ) (𝓝 0) := by simpa using hC.norm
  have onSet (s : Set ℝ) (cv : Convex ℝ s) (op : IsOpen s) (out : ∀ t ∈ s, R < |t|) :
      ∃ M d : ℝ, 0≤M ∧ 0<d ∧ ∀ t ∈ s, ‖f t‖ ≤ M * Real.exp (-d*|t|) := by
    by_cases nontriv : ∃ a ∈ s, f a ≠ 0
    · obtain ⟨a,ha,an⟩ := nontriv
      obtain ⟨L,hl,hs⟩ := exponential_tail_of_wigner_nonnegative cv op f hf h₂ hC' hi
        (fun q hq => positive q (out _ hq)) ha an
      exact extend_tail_on hk hl hs
    · push Not at nontriv
      refine ⟨0,1,le_rfl,zero_lt_one,?_⟩
      intro t ht; simp [nontriv t ht]
  obtain ⟨M,d,hm,hd,hpos⟩ := onSet (Ioi R) (convex_Ioi _) isOpen_Ioi
    (fun t ht => (show R<t from ht).trans_le (le_abs_self _))
  obtain ⟨N,e,hn,he,hneg⟩ := onSet (Iio (-R)) (convex_Iio _) isOpen_Iio
    (fun t ht => (by linarith [show t < -R from ht, neg_le_abs t] : R < |t|))
  let g := min d e
  let B := max (max M N) (K*Real.exp (g*R))
  have eg : 0<g := lt_min hd he
  have bM : M≤B := (le_max_left _ _).trans (le_max_left _ _)
  have bN : N≤B := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨B,g,hm.trans bM,eg,?_⟩
  intro t
  by_cases rp : R<t
  · apply (hpos t rp).trans
    apply mul_le_mul bM _ (Real.exp_pos _).le (hm.trans bM)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (abs_nonneg _)
  by_cases rn : t < -R
  · apply (hneg t rn).trans
    apply mul_le_mul bN _ (Real.exp_pos _).le (hn.trans bN)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (abs_nonneg _)
  have tbound : |t| ≤ R := abs_le.mpr ⟨le_of_not_gt rn, le_of_not_gt rp⟩
  have hk0 := (norm_nonneg (f t)).trans (hk t)
  calc
    ‖f t‖ ≤ K := hk t
    _ ≤ K*Real.exp (g*(R - |t|)) :=
      le_mul_of_one_le_right hk0 (Real.one_le_exp_iff.mpr (mul_nonneg eg.le (sub_nonneg.mpr tbound)))
    _ = (K*Real.exp (g*R))*Real.exp (-g*|t|) := by rw [mul_assoc,←Real.exp_add]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- The symmetric-lag correlation decays at an exponential rate uniform in
the position coordinate. -/
theorem correlation_decay {f : ℝ → ℂ} {M d : ℝ} (hM : 0≤M) (hd : 0<d)
    (bd : ∀ t, ‖f t‖ ≤ M*Real.exp (-d*|t|)) (q t : ℝ) :
    ‖correlation f q t‖ ≤ M^2*Real.exp (-(2*d)*|t|) := by
  have tri := abs_sub (q+t) (q-t)
  rw [show (q+t)-(q-t)=2*t by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at tri
  rw [correlation,norm_mul,norm_star]
  calc
    _ ≤ (M*Real.exp (-d*|q+t|))*(M*Real.exp (-d*|q-t|)) :=
      mul_le_mul (bd _) (bd _) (norm_nonneg _) (by positivity)
    _ = M^2*Real.exp (-d*(|q+t|+|q-t|)) := by rw [mul_add,Real.exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left tri hd.le]

theorem continuous_wigner_of_exp {f : ℝ → ℂ} (hf : Continuous f) {M d : ℝ}
    (hM : 0≤M) (hd : 0<d) (bd : ∀ t, ‖f t‖ ≤ M*Real.exp (-d*|t|)) :
    Continuous (fun z : ℝ × ℝ => WignerHusimi.wigner f z.1 z.2) := by
  let G := fun (z : ℝ × ℝ) (t : ℝ) => Complex.exp (((-2*Real.pi*(z.2*t):ℝ):ℂ)*I) *
    correlation f z.1 t
  have eq (z : ℝ × ℝ) : WignerHusimi.wigner f z.1 z.2 = ∫ t : ℝ, G z t := by
    rw [WignerHusimi.wigner,Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with t
    simp only [G,WignerLogTail.correlation,RCLike.inner_apply,conj_trivial,smul_eq_mul,
      Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_neg]
  simp_rw [eq]
  apply continuous_of_dominated (bound := fun t : ℝ => M^2*Real.exp (-(2*d)*|t|))
  · intro z; dsimp [G,correlation]; fun_prop
  · intro z
    filter_upwards with t
    dsimp only [G]; rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact correlation_decay hM hd bd _ _
  · exact (abs_exp_integrable (by positivity : 0<2*d)).const_mul _
  · filter_upwards with t; dsimp [G,correlation]; fun_prop

#print axioms continuous_wigner_of_exp
#print axioms exponential_bound_of_wigner
#print axioms fourier_analytic
#print axioms fourier_zero_of_local
end WignerFourierTail
