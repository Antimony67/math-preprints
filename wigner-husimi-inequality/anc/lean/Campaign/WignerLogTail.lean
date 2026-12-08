module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp

/-! Two estimates used in the proof about bounded Wigner negativity.
Log-concavity is expressed on the positive support, so zeros are allowed.
The Fourier statements concern a single nonnegative section. -/

public section

namespace WignerLogTail

open MeasureTheory

/-- A closed set containing the ends and the midpoints of its points
contains the whole interval. -/
private theorem unit_interval_of_midpoints {A : Set ℝ} (hc : IsClosed A)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    (hm : ∀ i ∈ A, ∀ j ∈ A, (i+j)/2 ∈ A) : Set.Icc 0 1 ⊆ A := by
  intro t ht
  by_contra hbad
  have hleft : (Set.Icc 0 t ∩ A).Nonempty := ⟨0, ⟨⟨le_rfl,ht.1⟩,h0⟩⟩
  have hright : (Set.Icc t 1 ∩ A).Nonempty := ⟨1, ⟨⟨ht.2,le_rfl⟩,h1⟩⟩
  obtain ⟨i, hi, hmax⟩ := (isCompact_Icc.inter_right hc).exists_isMaxOn hleft
    (continuous_id.continuousOn)
  obtain ⟨j, hj, hmin⟩ := (isCompact_Icc.inter_right hc).exists_isMinOn hright
    (continuous_id.continuousOn)
  have hil : i < t := hi.1.2.lt_of_ne (fun he => hbad (he ▸ hi.2))
  have hjr : t < j := hj.1.1.lt_of_ne (fun he => hbad (he ▸ hj.2))
  have hmid := hm i hi.2 j hj.2
  rcases le_total ((i+j)/2) t with h | h
  · have hlo := hi.1.1
    have hb : (i+j)/2 ∈ Set.Icc 0 t ∩ A := ⟨⟨by linarith, h⟩, hmid⟩
    have hcontra : (i+j)/2 ≤ i := hmax hb
    linarith
  · have hhi := hj.1.2
    have hb : (i+j)/2 ∈ Set.Icc t 1 ∩ A := ⟨⟨h, by linarith⟩, hmid⟩
    have hcontra : j ≤ (i+j)/2 := hmin hb
    linarith

/-- A continuous nonnegative function obeying the multiplicative midpoint
inequality on a convex domain is log-concave on its positive support. -/
theorem log_concave_of_midpoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {u : E → ℝ} (hs : Convex ℝ s) (hu : Continuous u)
    (hn : ∀ z ∈ s, 0 ≤ u z)
    (hm : ∀ v ∈ s, ∀ w ∈ s, u v * u w ≤ (u ((1/2 : ℝ) • v + (1/2 : ℝ) • w)) ^ 2) :
    ConcaveOn ℝ (s ∩ {y | 0 < u y}) (Real.log ∘ u) := by
  have interp (v w : E) (hv : v ∈ s ∩ {y | 0 < u y}) (hw : w ∈ s ∩ {y | 0 < u y})
      {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
      Real.exp ((1-t)*Real.log (u v) + t*Real.log (u w)) ≤ u (AffineMap.lineMap v w t) := by
    let y := fun (r : ℝ) => (1-r) • v + r • w
    let ell := fun (r : ℝ) => (1-r)*Real.log (u v) + r*Real.log (u w)
    let A := Set.Icc 0 1 ∩ {r | Real.exp (ell r) ≤ u (y r)}
    have hy : Continuous y := by dsimp [y]; fun_prop
    have he : Continuous ell := by dsimp [ell]; fun_prop
    have hclosed : IsClosed A := isClosed_Icc.inter (isClosed_le he.rexp (hu.comp hy))
    have h0 : 0 ∈ A := ⟨⟨le_rfl, zero_le_one⟩, by simp [ell, y, Real.exp_log hv.2]⟩
    have h1 : 1 ∈ A := ⟨⟨zero_le_one, le_rfl⟩, by simp [ell, y, Real.exp_log hw.2]⟩
    have hs_y {r : ℝ} (hr : r ∈ Set.Icc 0 1) : y r ∈ s :=
      hs hv.1 hw.1 (sub_nonneg.2 hr.2) hr.1 (by ring)
    have hmA (i : ℝ) (hi : i ∈ A) (j : ℝ) (hj : j ∈ A) : (i+j)/2 ∈ A := by
      obtain ⟨⟨hi₀, hi₁⟩, hie⟩ := hi
      obtain ⟨⟨hj₀, hj₁⟩, hje⟩ := hj
      have hmid : (i+j)/2 ∈ Set.Icc 0 1 := ⟨by linarith, by linarith⟩
      refine ⟨hmid, ?_⟩
      have hy_mid : (1/2 : ℝ) • y i + (1/2 : ℝ) • y j = y ((i+j)/2) := by
        dsimp [y]
        module
      have hb := hm _ (hs_y ⟨hi₀,hi₁⟩) _ (hs_y ⟨hj₀,hj₁⟩)
      rw [hy_mid] at hb
      have hprod : Real.exp (ell i) * Real.exp (ell j) ≤ u (y i) * u (y j) :=
        mul_le_mul hie hje (Real.exp_pos _).le (hn _ (hs_y ⟨hi₀,hi₁⟩))
      have heq : Real.exp (ell ((i+j)/2)) ^ 2 = Real.exp (ell i) * Real.exp (ell j) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp [ell]
        ring
      change Real.exp (ell ((i+j)/2)) ≤ u (y ((i+j)/2))
      exact le_of_sq_le_sq (heq.trans_le (hprod.trans hb)) (hn _ (hs_y hmid))
    have h := unit_interval_of_midpoints hclosed h0 h1 hmA ht
    simpa [y, ell, AffineMap.lineMap_apply_module] using h.2
  constructor
  · intro v hv w hw a b ha hb hab
    have hi := interp v w hv hw (show b ∈ Set.Icc 0 1 from ⟨hb, by linarith⟩)
    have heq : 1-b = a := by linarith
    rw [AffineMap.lineMap_apply_module, heq] at hi
    exact ⟨hs hv.1 hw.1 ha hb hab, (Real.exp_pos _).trans_le hi⟩
  · intro v hv w hw a b ha hb hab
    have hi := interp v w hv hw (show b ∈ Set.Icc 0 1 from ⟨hb, by linarith⟩)
    have heq : 1-b = a := by linarith
    rw [AffineMap.lineMap_apply_module, heq] at hi
    simpa using Real.log_le_log (Real.exp_pos _) hi

/-- A factor-of-two drop at radius `L` yields an exponential upper bound
throughout the exterior of that sphere in the domain. The positive support
is convex as part of the `ConcaveOn` hypothesis. -/
theorem exponential_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {u : E → ℝ} {a x : E} {L : ℝ}
    (hc : ConcaveOn ℝ (s ∩ {y | 0 < u y}) (Real.log ∘ u))
    (ha : a ∈ s) (hpos : 0 < u a) (hL : 0 < L)
    (hhalf : ∀ y ∈ s, dist y a = L → u y ≤ u a / 2)
    (hx : x ∈ s) (hfar : L ≤ dist x a) :
    u x ≤ u a * Real.exp (-Real.log 2 * dist x a / L) := by
  by_cases hux : 0 < u x
  · have hd : 0 < dist x a := hL.trans_le hfar
    let t := L / dist x a
    have ht : 0 < t := div_pos hL hd
    have ht' : t ≤ 1 := (div_le_one hd).2 hfar
    have hw : 1 - t + t = 1 := by ring
    have ha' : a ∈ s ∩ {y | 0 < u y} := ⟨ha, hpos⟩
    have hx' : x ∈ s ∩ {y | 0 < u y} := ⟨hx, hux⟩
    let y := AffineMap.lineMap a x t
    have hy : y ∈ s ∩ {y | 0 < u y} := by
      simpa [y, AffineMap.lineMap_apply_module] using hc.1 ha' hx' (sub_nonneg.2 ht') ht.le hw
    have hy_dist : dist y a = L := by
      rw [show y = AffineMap.lineMap a x t from rfl, dist_lineMap_left, Real.norm_eq_abs,
        abs_of_pos ht, dist_comm a x]
      exact div_mul_cancel₀ L hd.ne'
    have hlow : (1 - t) * Real.log (u a) + t * Real.log (u x) ≤ Real.log (u y) := by
      simpa [y, AffineMap.lineMap_apply_module] using hc.2 ha' hx' (sub_nonneg.2 ht') ht.le hw
    have hup := Real.log_le_log hy.2 (hhalf y hy.1 hy_dist)
    rw [Real.log_div hpos.ne' (by norm_num)] at hup
    have hl : Real.log (u x) - Real.log (u a) ≤ -Real.log 2 / t := by
      apply (le_div_iff₀ ht).2
      nlinarith
    have ht_eq : -Real.log 2 / t = -Real.log 2 * dist x a / L := by
      dsimp [t]
      field_simp
    rw [ht_eq] at hl
    calc
      u x = Real.exp (Real.log (u x)) := (Real.exp_log hux).symm
      _ ≤ Real.exp (Real.log (u a) + (-Real.log 2 * dist x a / L)) :=
        Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log hpos]
  · exact (le_of_not_gt hux).trans (mul_nonneg hpos.le (Real.exp_pos _).le)

/-- The modulus of the inverse Fourier integral of a nonnegative density
at any phase is at most its integral at phase zero. -/
theorem norm_phase_integral_le {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (w phase : A → ℝ) (hw : ∀ᵐ p ∂μ, 0 ≤ w p) :
    ‖∫ p, (w p : ℂ) * Complex.exp ((phase p : ℂ) * Complex.I) ∂μ‖ ≤ ∫ p, w p ∂μ := by
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  filter_upwards [hw] with p hp
  simp [Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs, abs_of_nonneg hp]

/-- When a Fourier inversion identity identifies a position section with
`f(q+t) conj(f(q-t))`, nonnegativity of the section bounds this product by
its diagonal value at `t = 0`. -/
theorem midpoint_bound_of_inversion {E A : Type*} [AddCommGroup E] [MeasurableSpace A]
    (μ : Measure A) (w : A → ℝ) (phase : E → A → ℝ) (f : E → ℂ) (q : E)
    (hw : ∀ᵐ p ∂μ, 0 ≤ w p) (hzero : ∀ p, phase 0 p = 0)
    (hinv : ∀ t, f (q + t) * star (f (q - t)) =
      ∫ p, (w p : ℂ) * Complex.exp ((phase t p : ℂ) * Complex.I) ∂μ) (t : E) :
    ‖f (q + t)‖ * ‖f (q - t)‖ ≤ ‖f q‖ ^ 2 := by
  have hbase := congrArg norm (hinv 0)
  simp [hzero, integral_complex_ofReal, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg_of_ae hw)] at hbase
  calc
    ‖f (q + t)‖ * ‖f (q - t)‖ = ‖f (q + t) * star (f (q - t))‖ := by simp
    _ ≤ ∫ p, w p ∂μ := hinv t ▸ norm_phase_integral_le μ w (phase t) hw
    _ = ‖f q‖ ^ 2 := by simpa [sq] using hbase.symm

/-- A pointwise midpoint inequality gives exponential decay at infinity on
each convex region where the wavefunction has a nonzero anchor. -/
theorem exponential_tail_of_centered_midpoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (f : E → ℂ) (hf : Continuous f)
    (hvanish : Filter.Tendsto (fun x => ‖f x‖) (Filter.cocompact E) (nhds 0))
    (hsection : ∀ q ∈ s, ∀ t, ‖f (q + t)‖ * ‖f (q - t)‖ ≤ ‖f q‖ ^ 2)
    {a : E} (ha : a ∈ s) (hanchor : f a ≠ 0) :
    ∃ L > 0, ∀ x ∈ s, L ≤ dist x a →
      ‖f x‖ ≤ ‖f a‖ * Real.exp (-Real.log 2 * dist x a / L) := by
  have hmid (v : E) (hv : v ∈ s) (z : E) (hz : z ∈ s) :
      ‖f v‖ * ‖f z‖ ≤ ‖f ((1/2 : ℝ) • v + (1/2 : ℝ) • z)‖ ^ 2 := by
    let q := (1/2 : ℝ) • v + (1/2 : ℝ) • z
    let t := (1/2 : ℝ) • v - (1/2 : ℝ) • z
    have hq : q ∈ s := hs hv hz (by norm_num) (by norm_num) (by norm_num)
    have heq₁ : q + t = v := by dsimp [q,t]; module
    have heq₂ : q - t = z := by dsimp [q,t]; module
    simpa only [heq₁, heq₂] using hsection q hq t
  have hlog := log_concave_of_midpoint hs hf.norm (fun z _ => norm_nonneg (f z)) hmid
  have hpos := norm_pos_iff.mpr hanchor
  have hsmall : {x | ‖f x‖ < ‖f a‖ / 2} ∈ Filter.cocompact E :=
    hvanish (gt_mem_nhds (half_pos hpos))
  obtain ⟨r, hr⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hsmall a
  let L := max r 0 + 1
  have hL : 0 < L := by dsimp [L]; linarith [le_max_right r 0]
  have hrL : r < L := by dsimp [L]; linarith [le_max_left r 0]
  refine ⟨L, hL, fun x hx hfar => exponential_tail hlog ha hpos hL ?_ hx hfar⟩
  intro y _ hy
  have hy' : y ∈ (Metric.closedBall a r)ᶜ := by
    simpa [Metric.mem_closedBall, hy] using hrL
  exact (hr hy' : ‖f y‖ < ‖f a‖ / 2).le

/-- On a convex region with nonnegative Fourier sections, a continuous
wavefunction vanishing at infinity has an exponential tail about any anchor
where it is nonzero. Fourier inversion is the only identity about the
wavefunction and the sections required here. -/
theorem exponential_tail_of_fourier_sections {E A : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace A] (μ : Measure A)
    {s : Set E} (hs : Convex ℝ s) (f : E → ℂ) (hf : Continuous f)
    (hvanish : Filter.Tendsto (fun x => ‖f x‖) (Filter.cocompact E) (nhds 0))
    (w : E → A → ℝ) (phase : E → A → ℝ)
    (hn : ∀ q ∈ s, ∀ᵐ p ∂μ, 0 ≤ w q p) (hzero : ∀ p, phase 0 p = 0)
    (hinv : ∀ q ∈ s, ∀ t, f (q + t) * star (f (q - t)) =
      ∫ p, (w q p : ℂ) * Complex.exp ((phase t p : ℂ) * Complex.I) ∂μ)
    {a : E} (ha : a ∈ s) (hanchor : f a ≠ 0) :
    ∃ L > 0, ∀ x ∈ s, L ≤ dist x a →
      ‖f x‖ ≤ ‖f a‖ * Real.exp (-Real.log 2 * dist x a / L) := by
  exact exponential_tail_of_centered_midpoint hs f hf hvanish (fun q hq =>
    midpoint_bound_of_inversion μ (w q) phase f q (hn q hq) hzero (hinv q hq)) ha hanchor

open scoped FourierTransform RealInnerProductSpace ComplexOrder

/-- Symmetric lag kernel with increments `±t`. Its Fourier transform in `t`
is the Wigner distribution with a rescaled frequency coordinate and a positive
normalization factor. -/
def correlation {E : Type*} [AddCommGroup E] (f : E → ℂ) (q t : E) : ℂ :=
  f (q + t) * star (f (q - t))

/-- An open convex region of nonnegative Wigner sections forces exponential
decay there for a continuous `C₀ ∩ L²` wavefunction with integrable Wigner
distribution. This uses Mathlib's Fourier inversion and Fubini theorems. -/
theorem exponential_tail_of_wigner_nonnegative {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : Convex ℝ s) (hsOpen : IsOpen s) (f : E → ℂ)
    (hf : Continuous f) (hL2 : MemLp f 2)
    (hvanish : Filter.Tendsto (fun x => ‖f x‖) (Filter.cocompact E) (nhds 0))
    (hW : Integrable (fun z : E × E => 𝓕 (correlation f z.1) z.2)
      (volume.prod volume))
    (hn : ∀ q ∈ s, ∀ᵐ p ∂volume, 0 ≤ 𝓕 (correlation f q) p)
    {a : E} (ha : a ∈ s) (hanchor : f a ≠ 0) :
    ∃ L > 0, ∀ x ∈ s, L ≤ dist x a →
      ‖f x‖ ≤ ‖f a‖ * Real.exp (-Real.log 2 * dist x a / L) := by
  have hk (q : E) : Integrable (correlation f q) := by
    exact (hL2.comp_measurePreserving (measurePreserving_add_left volume q)).integrable_mul
      ((hL2.comp_measurePreserving (volume.measurePreserving_sub_left q)).star)
  have good : ∀ᵐ q ∂volume, q ∈ s → ∀ t, ‖f (q+t)‖ * ‖f (q-t)‖ ≤ ‖f q‖ ^ 2 := by
    filter_upwards [hW.prod_right_ae] with q hq_int
    intro hq
    let w := fun p => (𝓕 (correlation f q) p).re
    let phase := fun (t p : E) => 2 * Real.pi * ⟪p,t⟫
    apply midpoint_bound_of_inversion volume w phase f q
    · filter_upwards [hn q hq] with p hp using (Complex.nonneg_iff.mp hp).1
    · simp [phase]
    · intro t
      have hc : Continuous (correlation f q) := by unfold correlation; fun_prop
      calc
        f (q+t) * star (f (q-t)) = 𝓕⁻ (𝓕 (correlation f q)) t :=
          ((hk q).fourierInv_fourier_eq hq_int hc.continuousAt).symm
        _ = _ := by
          rw [Real.fourierInv_eq']
          apply integral_congr_ae
          filter_upwards [hn q hq] with p hp
          have hre : 𝓕 (correlation f q) p = (w p : ℂ) :=
            Complex.ext rfl (Complex.nonneg_iff.mp hp).2.symm
          simp only [smul_eq_mul, hre, phase, mul_comm]
  apply exponential_tail_of_centered_midpoint hs f hf hvanish _ ha hanchor
  intro q hq t
  by_contra! hbad
  let bad := s ∩ {z : E | ‖f z‖ ^ 2 < ‖f (z+t)‖ * ‖f (z-t)‖}
  have hopen : IsOpen bad := hsOpen.inter (isOpen_lt (by fun_prop) (by fun_prop))
  obtain ⟨z, hzgood, hz⟩ := (volume.dense_of_ae good).exists_mem_open hopen
    (show bad.Nonempty from ⟨q,hq,hbad⟩)
  exact (not_lt_of_ge (hzgood hz.1 t)) hz.2

end WignerLogTail
