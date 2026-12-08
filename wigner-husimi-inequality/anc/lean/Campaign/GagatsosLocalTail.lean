import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Tail estimate on each physical polar ray, in the variable X = |w|²/2. -/
noncomputable section
namespace GagatsosLocalTail
open MeasureTheory Real Set Filter
open scoped Topology

def errorBound (C a r l σ X : ℝ) :=
  C*(Real.exp (-a*σ-(1-r)*X) + Real.exp (-2*a*σ-l*X))

private theorem int_tail (b : ℝ) (hb : 0 < b) (d y : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (d-b*x)) (Ioi y) ∧
      (∫ x in Ioi y, Real.exp (d-b*x)) = Real.exp (d-b*y)/b := by
  have he (x : ℝ) : Real.exp (d-b*x)=Real.exp d*Real.exp ((-b)*x) := by
    rw [←Real.exp_add]; congr 1; ring
  simp_rw [he]
  have hi := integral_exp_mul_Ioi (neg_lt_zero.mpr hb) y
  have hi' : IntegrableOn (fun x : ℝ => Real.exp ((-b)*x)) (Ioi y) := by
    by_contra hn
    rw [integral_undef hn] at hi
    have h := Real.exp_pos ((-b)*y)
    have := (div_ne_zero (neg_ne_zero.mpr h.ne') (neg_ne_zero.mpr hb.ne'))
    exact this hi.symm
  exact ⟨hi'.const_mul _,by rw [integral_const_mul,hi]; ring⟩

/-- From the two Gaussian bounds on the cross and excited blocks, positivity holds
in the disk, and the entire exterior negative integral is exponentially small. -/
theorem ray_estimate {C T a r l p σ : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hr' : r < 1)
    (hl : 0 < l) (hl' : l ≤ 1) (hσ : 0 ≤ σ) (hp : 0 ≤ p)
    (ha : r*p ≤ a) (ha' : (1-l)*p ≤ 2*a)
    (small : C*(Real.exp (-(a-r*p)*σ)+Real.exp (-(2*a-(1-l)*p)*σ)) ≤ T)
    (F : ℝ → ℝ) (hm : Measurable F)
    (he : ∀ X, 0 ≤ X → |F X - T*Real.exp (-X)| ≤ errorBound C a r l σ X) :
    (∀ X ∈ Icc 0 (p*σ), 0 ≤ F X) ∧
      (∫ X in Ioi (p*σ), max 0 (-F X)) ≤ C*(1/(1-r)+1/l)*Real.exp (-p*σ) := by
  have et : 0 ≤ T := le_trans (by positivity) small
  constructor
  · intro X hx
    have h₁ : -a*σ-(1-r)*X ≤ -(a-r*p)*σ+(-X) := by
      nlinarith only [mul_le_mul_of_nonneg_left hx.2 hr]
    have h₂ : -2*a*σ-l*X ≤ -(2*a-(1-l)*p)*σ+(-X) := by
      nlinarith only [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr hl')]
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add (Real.exp_le_exp.mpr h₁) (Real.exp_le_exp.mpr h₂)) hC
    simp only [Real.exp_add] at hh
    have bs := mul_le_mul_of_nonneg_right small (Real.exp_pos (-X)).le
    have hb := (abs_le.mp (he X hx.1)).1
    dsimp [errorBound] at hb
    nlinarith only [hh,bs,hb]
  · obtain ⟨i₁,e₁⟩ := int_tail (1-r) (sub_pos.mpr hr') (-a*σ) (p*σ)
    obtain ⟨i₂,e₂⟩ := int_tail l hl (-2*a*σ) (p*σ)
    have upper : IntegrableOn (errorBound C a r l σ) (Ioi (p*σ)) := (i₁.add i₂).const_mul C
    have bnd : ∀ X ∈ Ioi (p*σ), max 0 (-F X) ≤ errorBound C a r l σ X := by
      intro X hx
      have hh := (abs_le.mp (he X ((mul_nonneg hp hσ).trans hx.le))).1
      have pos : 0 ≤ errorBound C a r l σ X := by unfold errorBound; positivity
      exact max_le pos (by nlinarith only [hh,mul_nonneg et (Real.exp_pos (-X)).le])
    have hi : IntegrableOn (fun X => max 0 (-F X)) (Ioi (p*σ)) := by
      apply upper.mono' (measurable_const.max hm.neg).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hx
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact bnd X hx
    have bd := setIntegral_mono_on hi upper measurableSet_Ioi bnd
    rw [show (∫ X in Ioi (p*σ), errorBound C a r l σ X) =
      C*(Real.exp (-a*σ-(1-r)*(p*σ))/(1-r)+Real.exp (-2*a*σ-l*(p*σ))/l) by
      unfold errorBound
      rw [integral_const_mul,integral_add i₁ i₂,e₁,e₂]] at bd
    apply bd.trans
    have b₁ : -a*σ-(1-r)*(p*σ) ≤ -p*σ := by
      nlinarith only [mul_le_mul_of_nonneg_right ha hσ]
    have b₂ : -2*a*σ-l*(p*σ) ≤ -p*σ := by
      nlinarith only [mul_le_mul_of_nonneg_right ha' hσ]
    have ub := mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr b₁) (sub_nonneg.mpr hr'.le))
        (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr b₂) hl.le)) hC
    exact ub.trans_eq (by ring)

/-- The smallness condition needed in the disk holds uniformly for large σ. -/
theorem eventually_small {C a r l p : ℝ} (h : r*p<a) (h' : (1-l)*p<2*a) :
    ∀ᶠ σ : ℝ in atTop,
      C*(Real.exp (-(a-r*p)*σ)+Real.exp (-(2*a-(1-l)*p)*σ)) ≤ 1/2 := by
  have e {b : ℝ} (hb : 0 < b) :
      Tendsto (fun σ : ℝ => Real.exp (-b*σ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_const_mul_atTop_of_pos hb).mpr tendsto_id)
  have hz := (e (sub_pos.mpr h)).add (e (sub_pos.mpr h'))
  have ht : Tendsto (fun σ : ℝ => C*(Real.exp (-(a-r*p)*σ)+Real.exp (-(2*a-(1-l)*p)*σ)))
      atTop (𝓝 0) := by simpa only [add_zero,mul_zero] using hz.const_mul C
  exact (ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).mono (fun _ hσ => hσ.le)

/-- Square norm of the weighted row of displaced-parity matrix elements involving the vacuum. -/
theorem vacuum_row_sum (r X : ℝ) :
    Real.exp (-2*X)*(∑' n : ℕ, r^n*(2*X)^n/(n.factorial:ℝ)) =
      Real.exp (-2*(1-r)*X) := by
  simp_rw [←mul_pow]
  rw [(NormedSpace.expSeries_div_hasSum_exp (r*(2*X))).tsum_eq,
    ← Real.exp_eq_exp_ℝ,←Real.exp_add]
  congr 1
  ring

/-- The exact two-dimensional Gaussian integral in the thermal displaced-state overlap. -/
theorem thermal_overlap (s : ℝ) (hs : 0 < s) (w : ℂ) :
    (1/(Real.pi*s)) * (∫ z : ℂ, Real.exp (-‖z‖^2/s)*Real.exp (-‖z-w‖^2)) =
      (1/(1+s))*Real.exp (-‖w‖^2/(1+s)) := by
  have hd : (1+s) ≠ 0 := by linarith
  let b := (1+s)/s
  let v := (s/(1+s)) • w
  have hb : 0<b := div_pos (by linarith) hs
  have complete (z : ℂ) : -‖z‖^2/s-‖z-w‖^2= -‖w‖^2/(1+s)-b*‖z-v‖^2 := by
    simp only [b,v,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,add_zero]
    field_simp
    ring
  have ker (z : ℂ) : Real.exp (-‖z‖^2/s)*Real.exp (-‖z-w‖^2) =
      Real.exp (-‖w‖^2/(1+s))*Real.exp (-b*‖z-v‖^2) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    simpa only [sub_eq_add_neg,neg_mul] using complete z
  simp_rw [ker]
  rw [integral_const_mul,integral_sub_right_eq_self (fun z : ℂ => Real.exp (-b*‖z‖^2)) v,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=ℂ) hb,Complex.finrank_real_complex]
  dsimp [b]
  norm_num
  field_simp [Real.pi_ne_zero,hs.ne',hd]

/-- The interpolation parameter has an explicit optimizer, from u ≤ exp(u−1). -/
theorem optimal_exponent (s : ℝ) (hs : 0 < s) (θ : ℝ) :
    (1-θ)*Real.exp (2*s*θ) ≤ Real.exp (2*s-1)/(2*s) := by
  apply (le_div_iff₀ (by positivity : 0<2*s)).2
  have e := Real.add_one_le_exp (2*s*(1-θ)-1)
  have e' : 2*s*(1-θ) ≤ Real.exp (2*s*(1-θ)-1) := by linarith
  have m := mul_le_mul_of_nonneg_right e' (Real.exp_pos (2*s*θ)).le
  rw [←Real.exp_add] at m
  convert m using 1 <;> ring_nf

theorem exponent_at_optimizer (s : ℝ) (hs : 0 < s) :
    (1-(1-1/(2*s)))*Real.exp (2*s*(1-1/(2*s))) = Real.exp (2*s-1)/(2*s) := by
  have e : 2*s*(1-1/(2*s))=2*s-1 := by field_simp
  rw [e]; ring

end GagatsosLocalTail
