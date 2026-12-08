import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A second-order expansion of the integrated complex modulus for an
arbitrary probability measure and square-integrable complex coefficients. -/
noncomputable section
namespace GagatsosIntegratedModulus
open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate

def perturbed (t : ℝ) (a b : ℂ) : ℂ := 1+(t:ℂ)*(a+(t:ℂ)*b)
private def remainder (t : ℝ) (a b : ℂ) : ℝ :=
  (‖perturbed t a b‖-(perturbed t a b).re)/t^2

/-- A global bound, including perturbed values on the negative real axis. -/
theorem norm_sub_re_bounds (z : ℂ) : 0 ≤ ‖z‖-z.re ∧ ‖z‖-z.re ≤ ‖z-1‖^2/2 := by
  refine ⟨sub_nonneg.mpr (Complex.re_le_norm _),?_⟩
  have e : ‖z-1‖^2=‖z‖^2+1-2*z.re := by
    simp only [Complex.sq_norm,Complex.normSq_sub,map_one,mul_one]
  rw [e]; nlinarith only [sq_nonneg (‖z‖-1)]

private theorem remainder_bound {t : ℝ} (ht : 0<t) (h1 : t≤1) (a b : ℂ) :
    ‖remainder t a b‖ ≤ ‖a‖^2+‖b‖^2 := by
  let v := a+(t:ℂ)*b
  have hv : ‖v‖ ≤ ‖a‖+‖b‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) h1) _
  have eq : perturbed t a b-1=(t:ℂ)*v := by simp [perturbed,v]
  obtain ⟨l,u⟩ := norm_sub_re_bounds (perturbed t a b)
  rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,mul_pow] at u
  unfold remainder
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg l (sq_nonneg t))]
  apply (div_le_iff₀ (sq_pos_of_pos ht)).mpr
  have rb : ‖v‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2,sq_nonneg (‖a‖-‖b‖)]
  nlinarith only [u,mul_le_mul_of_nonneg_left rb (sq_nonneg t)]

private theorem remainder_limit (a b : ℂ) :
    Tendsto (fun t : ℝ => remainder t a b) (𝓝[>] 0) (𝓝 (a.im^2/2)) := by
  let v := fun t : ℝ => a+(t:ℂ)*b
  let den := fun t : ℝ => ‖perturbed t a b‖+(perturbed t a b).re
  have hd : Tendsto den (𝓝 0) (𝓝 2) := by
    have c : Continuous den := by dsimp [den,perturbed]; fun_prop
    convert c.tendsto 0 using 1; norm_num [den,perturbed]
  have num : Tendsto (fun t : ℝ => (v t).im^2) (𝓝 0) (𝓝 (a.im^2)) := by
    have c : Continuous (fun t : ℝ => (v t).im^2) := by dsimp [v]; fun_prop
    simpa [v] using c.tendsto 0
  have ratio := (num.div hd (by norm_num : (2:ℝ)≠0)).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply ratio.congr'
  filter_upwards [(hd.eventually_ne (by norm_num : (2:ℝ)≠0)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t he ht
  have ht' : t≠0 := (show 0<t from ht).ne'
  dsimp only [remainder,den,Pi.div_apply] at he ⊢
  have id := Complex.sq_norm_sub_sq_re (perturbed t a b)
  have im : (perturbed t a b).im=t*(v t).im := by
    change (1+(t:ℂ)*v t).im=_
    simp [Complex.mul_im]
  rw [im] at id
  apply (div_eq_div_iff he (pow_ne_zero 2 ht')).mpr
  nlinarith only [id]

/-- The first derivative is the mean real part; the second-order coefficient
is the mean real part of b plus half the quadratic imaginary moment of a. -/
theorem expansion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b : Ω → ℂ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    Tendsto (fun t : ℝ => ((∫ x,‖perturbed t (a x) (b x)‖ ∂μ)-1-t*(∫ x,(a x).re ∂μ))/t^2)
      (𝓝[>] 0) (𝓝 ((∫ x,(b x).re ∂μ)+(∫ x,(a x).im^2 ∂μ)/2)) := by
  have ga := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have gb := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  have ia : Integrable a μ := ha.integrable (by norm_num)
  have ib : Integrable b μ := hb.integrable (by norm_num)
  have ip (t : ℝ) : Integrable (fun x => perturbed t (a x) (b x)) μ :=
    (integrable_const (1:ℂ)).add ((ia.add (ib.const_mul (t:ℂ))).const_mul _)
  have rem_meas (t : ℝ) : AEStronglyMeasurable (fun x => remainder t (a x) (b x)) μ :=
    (((ip t).norm.sub (ip t).re).div_const _).aestronglyMeasurable
  have dom := tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=fun t x => remainder t (a x) (b x)) (f:=fun x => (a x).im^2/2)
    (fun x => ‖a x‖^2+‖b x‖^2) (Eventually.of_forall rem_meas)
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᵐ x ∂μ, ‖remainder t (a x) (b x)‖≤_ from by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
        with t ht h1
      exact ae_of_all _ (fun x => remainder_bound ht h1.le _ _))
    (ga.add gb) (ae_of_all _ (fun x => remainder_limit (a x) (b x)))
  rw [integral_div] at dom
  have H := dom.const_add (∫ x,(b x).re ∂μ)
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ne := (show 0<t from ht).ne'
  dsimp only [remainder]
  rw [integral_div,integral_sub (ip t).norm
    (show Integrable (fun x => (perturbed t (a x) (b x)).re) μ from (ip t).re)]
  have eq : (∫ x,(perturbed t (a x) (b x)).re ∂μ) =
      1+t*(∫ x,(a x).re ∂μ)+t^2*(∫ x,(b x).re ∂μ) := by
    have rech (x : Ω) : (perturbed t (a x) (b x)).re=1+t*((a x).re+t*(b x).re) := by
      simp [perturbed,Complex.mul_re]
    simp_rw [rech]
    have hi : Integrable (fun x => (a x).re+t*(b x).re) μ := ia.re.add (ib.re.const_mul t)
    rw [integral_add (integrable_const (1:ℝ)) (hi.const_mul t),integral_const,
      probReal_univ,one_smul,integral_const_mul,integral_add (show Integrable (fun x => (a x).re) μ from ia.re)
        (show Integrable (fun x => t*(b x).re) μ from ib.re.const_mul t),integral_const_mul]
    ring
  rw [eq]
  field_simp
  ring


def coherentMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a : Ω→ℂ) (t : ℝ) :=
  ∫ x,‖1+(t:ℂ)*a x‖ ∂μ

def crossMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a : Ω→ℂ) (v : Ω→ℝ) (t : ℝ) :=
  ∫ x,‖1+(t:ℂ)*(a x-conj (a x))-(t:ℂ)^2*(v x:ℂ)‖ ∂μ

theorem coherent_expansion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Ω→ℂ) (ha : MemLp a 2 μ) (centered : (∫ x,(a x).re ∂μ)=0) :
    Tendsto (fun t : ℝ => (coherentMean μ a t-1)/t^2) (𝓝[>] 0) (𝓝 ((∫ x,(a x).im^2 ∂μ)/2)) := by
  have law := expansion μ a (fun _ => 0) ha (memLp_const (0:ℂ))
  simpa only [coherentMean,perturbed,mul_zero,add_zero,Complex.zero_re,integral_zero,centered,sub_zero,zero_add] using law

theorem cross_expansion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Ω→ℂ) (v : Ω→ℝ) (ha : MemLp a 2 μ) (hv : MemLp v 2 μ) :
    Tendsto (fun t : ℝ => (crossMean μ a v t-1)/t^2) (𝓝[>] 0)
      (𝓝 (2*(∫ x,(a x).im^2 ∂μ)-(∫ x,v x ∂μ))) := by
  let p := fun x => a x-conj (a x)
  let b := fun x => -(v x:ℂ)
  have hp : MemLp p 2 μ := ha.sub ha.star
  have hb : MemLp b 2 μ := hv.ofReal.neg
  have law := expansion μ p b hp hb
  have til (t : ℝ) (x : Ω) : perturbed t (p x) (b x) =
      1+(t:ℂ)*(a x-conj (a x))-(t:ℂ)^2*(v x:ℂ) := by dsimp [p,b,perturbed]; ring
  have pR (x : Ω) : (p x).re=0 := by simp [p]
  have bR (x : Ω) : (b x).re= -v x := by simp [b]
  have pI (x : Ω) : (p x).im^2=4*(a x).im^2 := by simp [p]; ring
  simp only [til,pR,bR,pI,integral_zero,integral_neg,integral_const_mul,mul_zero,sub_zero] at law
  rw [show -(∫ x,v x ∂μ)+4*(∫ x,(a x).im^2 ∂μ)/2 =
    2*(∫ x,(a x).im^2 ∂μ)-(∫ x,v x ∂μ) by ring] at law
  exact law

/-- Passing from the coherent amplitude to the squared Husimi area doubles
its second-order coefficient when the linear term vanishes. -/
theorem square_expansion (f : ℝ→ℝ) (c : ℝ)
    (h : Tendsto (fun t : ℝ => (f t-1)/t^2) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ => ((f t)^2-1)/t^2) (𝓝[>] 0) (𝓝 (2*c)) := by
  have t2 : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 0) := by
    have cont : Continuous (fun t : ℝ => t^2) := by fun_prop
    simpa only [zero_pow (by decide : (2:ℕ)≠0)] using (cont.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have lim := (h.mul t2).add_const 1
  simp only [mul_zero,zero_add] at lim
  have f1 : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 1) := by
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 (show 0<t from ht).ne')]; ring
  have prod := h.mul (f1.add_const 1)
  rw [show c*(1+1)=2*c by ring] at prod
  apply prod.congr'
  filter_upwards with t
  ring

#print axioms expansion
#print axioms coherent_expansion
#print axioms cross_expansion
#print axioms square_expansion
end GagatsosIntegratedModulus
