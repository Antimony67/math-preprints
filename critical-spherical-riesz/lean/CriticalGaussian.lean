import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite Gaussian subtraction for the ordered inverse-square chord
energy on the unit two-sphere. The scale convention is N times squared
chord distance divided by four. The Fatou transfer specifies separately
its hypotheses on the spherical background and limiting Gaussian rows. -/
noncomputable section
namespace SphereCriticalGaussian
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology RealInnerProductSpace

abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev Point := Metric.sphere (0 : Ambient) 1
abbrev Configuration (N : ℕ) := Fin N → Point

variable {N : ℕ}

def chordSq (x : Configuration N) (i j : Fin N) : ℝ :=
  ‖(x i : Ambient) - (x j : Ambient)‖^2

def rate (x : Configuration N) (i j : Fin N) : ℝ := (N:ℝ)*chordSq x i j/4

/-- Every ordered pair of distinct indices is included once. -/
def energy (x : Configuration N) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, (chordSq x i j)⁻¹

/-- The normalized full profile G_N, including its N diagonal entries. -/
def heat (x : Configuration N) (t : ℝ) : ℝ :=
  (N:ℝ)⁻¹ * ∑ i, ∑ j, Real.exp (-rate x i j * t)

def offHeat (x : Configuration N) (t : ℝ) : ℝ :=
  (N:ℝ)⁻¹ * ∑ i, ∑ j ∈ univ.erase i, Real.exp (-rate x i j * t)

def background (N : ℕ) (t : ℝ) : ℝ := (1-Real.exp (-(N:ℝ)*t))/t

def splitProfile (x : Configuration N) (t : ℝ) : ℝ :=
  if t≤1 then heat x t-background N t else offHeat x t

def remainder (x : Configuration N) : ℝ :=
  (∫ t in Ioc (0:ℝ) 1, heat x t-background N t) +
    ∫ t in Ioi (1:ℝ), offHeat x t

theorem heat_eq (x : Configuration N) (hN : 0<N) (t : ℝ) :
    heat x t=offHeat x t+1 := by
  have hz : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have row (i : Fin N) : (∑ j,Real.exp (-rate x i j*t)) =
      (∑ j ∈ univ.erase i,Real.exp (-rate x i j*t))+1 := by
    simpa only [rate,chordSq,sub_self,norm_zero,zero_pow (by decide : 2≠0),
      mul_zero,zero_div,neg_zero,zero_mul,Real.exp_zero] using
      (Finset.sum_erase_add univ (fun j => Real.exp (-rate x i j*t)) (mem_univ i)).symm
  unfold heat offHeat
  simp only [row,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    mul_add,inv_mul_cancel₀ hz]

theorem offHeat_nonneg (x : Configuration N) (t : ℝ) : 0≤offHeat x t := by
  unfold offHeat
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)

private theorem rate_pos (x : Configuration N) (hN : 0<N) (hx : Function.Injective x)
    {i j : Fin N} (hj : j∈univ.erase i) : 0<rate x i j := by
  have hne : (x i:Ambient)≠(x j:Ambient) := by
    intro he
    exact (Finset.mem_erase.mp hj).1 (hx (Subtype.ext he)).symm
  unfold rate chordSq
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  exact div_pos (mul_pos hn (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))) (by norm_num)

theorem offHeat_integrable (x : Configuration N) (hN : 0<N) (hx : Function.Injective x) :
    IntegrableOn (offHeat x) (Ioi (0:ℝ)) := by
  unfold offHeat
  exact (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj =>
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (rate_pos x hN hx hj)) 0))).const_mul _

private theorem row_integral (x : Configuration N) (hN : 0<N) (hx : Function.Injective x)
    {i j : Fin N} (hj : j∈univ.erase i) :
    (∫ t in Ioi (0:ℝ), Real.exp (-rate x i j*t))=(4/(N:ℝ))*(chordSq x i j)⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (rate_pos x hN hx hj))]
  simp only [mul_zero,Real.exp_zero]
  unfold rate
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have hd : chordSq x i j≠0 := by
    intro hd
    have hp:=rate_pos x hN hx hj
    simp [rate,hd] at hp
  field_simp [hn,hd]

/-- Integration of the actual, finite off-diagonal Gaussian sum. -/
theorem mellin (x : Configuration N) (hN : 0<N) (hx : Function.Injective x) :
    (∫ t in Ioi (0:ℝ),offHeat x t)=4*energy x/(N:ℝ)^2 := by
  have h (i j : Fin N) (hj : j∈univ.erase i) :
      IntegrableOn (fun t => Real.exp (-rate x i j*t)) (Ioi (0:ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (rate_pos x hN hx hj)) 0
  calc
    _ = (N:ℝ)⁻¹*((4/(N:ℝ))*energy x) := by
      unfold offHeat energy
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (h i))]
      apply congrArg (fun r : ℝ => (N:ℝ)⁻¹*r)
      rw [Finset.mul_sum]
      apply sum_congr rfl; intro i _
      rw [integral_finsetSum _ (h i),Finset.mul_sum]
      apply sum_congr rfl; intro j hj
      exact row_integral x hN hx hj
    _ = _ := by
      have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
      field_simp [hn]

theorem background_bounds (N : ℕ) {t : ℝ} (ht : 0<t) :
    0≤background N t ∧ background N t≤N := by
  unfold background
  constructor
  · apply div_nonneg _ ht.le
    apply sub_nonneg.mpr
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg N)) ht.le)
  · apply (div_le_iff₀ ht).mpr
    linarith [Real.add_one_le_exp (-(N:ℝ)*t)]

theorem background_integrable (N : ℕ) :
    IntegrableOn (background N) (Ioc (0:ℝ) 1) := by
  have h : IntegrableOn (fun _ : ℝ => (N:ℝ)) (Ioc (0:ℝ) 1) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  apply h.mono'
  · apply Measurable.aestronglyMeasurable
    unfold background
    exact (measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))).div measurable_id
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))]
      with t ht
    rw [Real.norm_of_nonneg (background_bounds N ht.1).1]
    exact (background_bounds N ht.1).2

private theorem pieces (x : Configuration N) (hN : 0<N) (hx : Function.Injective x) :
    IntegrableOn (splitProfile x) (Ioc (0:ℝ) 1) ∧ IntegrableOn (splitProfile x) (Ioi (1:ℝ)) := by
  have h:=offHeat_integrable x hN hx
  have hlow := h.mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ ht => ht.1)
  have hhigh := h.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))
  have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc (0:ℝ) 1) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  constructor
  · apply ((hlow.add h1).sub (background_integrable N)).congr_fun _ measurableSet_Ioc
    intro t ht
    simp only [Pi.sub_apply,Pi.add_apply,splitProfile,ite_eq_left ht.2,heat_eq x hN]
  · apply hhigh.congr_fun _ measurableSet_Ioi
    intro t ht
    have hgt : (1:ℝ)<t := ht
    exact (ite_eq_right (not_le.mpr hgt) : splitProfile x t = offHeat x t).symm

theorem split_integral (x : Configuration N) (hN : 0<N) (hx : Function.Injective x) :
    (∫ t in Ioi (0:ℝ),splitProfile x t)=remainder x := by
  obtain ⟨hl,hh⟩:=pieces x hN hx
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hl hh]
  unfold remainder
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => ite_eq_left ht.2)
  · exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => ite_eq_right (not_le.mpr ht))

/-- The exact finite-N counterterm, without a spherical lower-bound hypothesis. -/
theorem counterterm (x : Configuration N) (hN : 0<N) (hx : Function.Injective x) :
    remainder x=4*energy x/(N:ℝ)^2 -
      ∫ t in Ioc (0:ℝ) 1, (background N t-1) := by
  have h:=offHeat_integrable x hN hx
  have hl := h.mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ ht => ht.1)
  have hh := h.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))
  have h1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc (0:ℝ) 1) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have split : (∫ t in Ioc (0:ℝ) 1,offHeat x t)+(∫ t in Ioi (1:ℝ),offHeat x t)=
      4*energy x/(N:ℝ)^2 := by
    rw [←setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hl hh,
      Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤1),mellin x hN hx]
  have e (t : ℝ) : heat x t-background N t=offHeat x t-(background N t-1) := by
    rw [heat_eq x hN]; ring
  unfold remainder
  simp_rw [e]
  have hb : IntegrableOn (fun t : ℝ => background N t-1) (Ioc (0:ℝ) 1) :=
    (background_integrable N).sub h1
  rw [integral_sub hl hb]
  linarith only [split]

/-- Fatou transfer for the two nonnegative parts. The dominance over the
explicit spherical background is a hypothesis of this declaration. A
pointwise lower bound on the limiting split profiles is also explicit. -/
theorem fatou_transfer {Ns : ℕ→ℕ} (x : (n:ℕ)→Configuration (Ns n))
    (hn : ∀n,0<Ns n) (hi : ∀n,Function.Injective (x n))
    (hSphere : ∀ n t, t∈Ioc (0:ℝ) 1 → background (Ns n) t ≤ heat (x n) t)
    (lower : ℝ→ℝ≥0∞)
    (hlim : ∀ t, 0<t → lower t ≤ liminf (fun n => ENNReal.ofReal (splitProfile (x n) t)) atTop) :
    (∫⁻ t in Ioi (0:ℝ),lower t) ≤ liminf (fun n => ENNReal.ofReal (remainder (x n))) atTop := by
  let μ := volume.restrict (Ioi (0:ℝ))
  have non (n : ℕ) : 0≤ᵐ[μ] splitProfile (x n) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    by_cases hl : t≤1
    · simpa only [Pi.zero_apply,splitProfile,ite_eq_left hl] using sub_nonneg.mpr (hSphere n t ⟨ht,hl⟩)
    · simpa only [Pi.zero_apply,splitProfile,ite_eq_right hl] using offHeat_nonneg (x n) t
  have it (n : ℕ) : Integrable (splitProfile (x n)) μ := by
    obtain ⟨a,b⟩:=pieces (x n) (hn n) (hi n)
    change IntegrableOn _ (Ioi (0:ℝ))
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤1)]
    exact a.union b
  have val (n : ℕ) :
      (∫⁻ t, ENNReal.ofReal (splitProfile (x n) t) ∂μ)=ENNReal.ofReal (remainder (x n)) := by
    rw [←ofReal_integral_eq_lintegral_ofReal (it n) (non n)]
    exact congrArg ENNReal.ofReal (split_integral (x n) (hn n) (hi n))
  calc
    _ ≤ ∫⁻ t, liminf (fun n => ENNReal.ofReal (splitProfile (x n) t)) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))]
        with t ht using hlim t ht
    _ ≤ _ := (lintegral_liminf_le' (μ:=μ) (u:=atTop)
      (fun n => (it n).1.aemeasurable.ennreal_ofReal)).trans_eq (by simp_rw [val])

/-- The integral of the Gaussian over a uniform squared chord coordinate
u=|x-y|²/4 on [0,1]. This declaration evaluates the scalar integral. -/
theorem uniform_chord_integral (N : ℕ) (hN : 0<N) {t : ℝ} (ht : 0<t) :
    (N:ℝ)*(∫ u in Ioc (0:ℝ) 1,Real.exp ((-(N:ℝ)*t)*u)) = background N t := by
  let c : ℝ := -(N:ℝ)*t
  have npos : 0<(N:ℝ) := by exact_mod_cast hN
  have hc : c<0 := by dsimp [c]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr npos) ht
  have low := (integrableOn_exp_mul_Ioi hc 0).mono_set
    (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ hu => hu.1)
  have tail := integrableOn_exp_mul_Ioi hc 1
  have eq : (∫ u in Ioc (0:ℝ) 1,Real.exp (c*u)) +
      (∫ u in Ioi (1:ℝ),Real.exp (c*u)) = ∫ u in Ioi (0:ℝ),Real.exp (c*u) := by
    rw [←setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi low tail,
      Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤1)]
  rw [integral_exp_mul_Ioi hc 1,integral_exp_mul_Ioi hc 0,mul_one,mul_zero,Real.exp_zero] at eq
  have val := eq_sub_of_add_eq eq
  unfold background
  change (N:ℝ)*(∫ u in Ioc (0:ℝ) 1,Real.exp (c*u))=(1-Real.exp c)/t
  rw [val]
  dsimp [c]
  field_simp [npos.ne',ht.ne'] <;> ring

open ProbabilityTheory in
private theorem gaussian_cos (v : Ambient) :
    (∫ k : Ambient,Real.cos ⟪k,v⟫ ∂stdGaussian Ambient)=Real.exp (-‖v‖^2/2) := by
  have hi : Integrable (fun k : Ambient => Complex.exp ((⟪k,v⟫:ℂ)*Complex.I))
      (stdGaussian Ambient) :=
    (integrable_const (1:ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun k => (Complex.norm_exp_ofReal_mul_I _).le)
  have hr := congrArg Complex.re (charFun_stdGaussian v)
  rw [charFun_apply] at hr
  have hr' := (integral_re hi).trans hr
  change (∫ k : Ambient, (Complex.exp ((⟪k,v⟫:ℂ)*Complex.I)).re ∂stdGaussian Ambient) =
    (Complex.exp (-(‖v‖:ℂ)^2/2)).re at hr'
  have cast : Complex.exp (-(‖v‖:ℂ)^2/2)=((Real.exp (-‖v‖^2/2):ℝ):ℂ) := by
    rw [Complex.ofReal_exp]; push_cast <;> rfl
  rw [cast,Complex.ofReal_re] at hr'
  simpa only [Complex.exp_ofReal_mul_I_re] using hr'

open ProbabilityTheory in
/-- Positive definiteness for any genuine finite signed configuration in
ambient Euclidean three-space. In particular the weights may be positive
on one finite array and negative on a comparison array. -/
theorem gaussian_finite_pos {I : Type*} [Fintype I] (y : I→Ambient) (w : I→ℝ)
    (s : ℝ) (hs : 0≤s) :
    0 ≤ ∑ i,∑ j,w i*w j*Real.exp (-s*‖y i-y j‖^2) := by
  let a := Real.sqrt (2*s)
  have ha : a^2=2*s := Real.sq_sqrt (by positivity)
  let ang (i : I) (k : Ambient) := ⟪k,a • y i⟫
  let K (i j : I) (k : Ambient) := (w i*w j)*Real.cos (ang i k-ang j k)
  have hi (i j : I) : Integrable (K i j) (stdGaussian Ambient) := by
    unfold K
    apply Integrable.const_mul
    apply (integrable_const (1:ℝ)).mono' (by dsimp [ang]; fun_prop)
    exact ae_of_all _ (fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have term (i j : I) :
      (∫ k, K i j k ∂stdGaussian Ambient)=(w i*w j)*Real.exp (-s*‖y i-y j‖^2) := by
    simp only [K,ang,integral_const_mul,←inner_sub_right,←smul_sub,gaussian_cos,norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs,ha]
    have e : -(2*s*‖y i-y j‖^2)/2 = -s*‖y i-y j‖^2 := by ring
    rw [e]
  have sq (b : I→ℝ) : (∑i,b i)^2=∑i,∑j,b i*b j := by
    rw [pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
  have non (k : Ambient) : 0≤∑ i,∑j,K i j k := by
    let C (i : I) := w i*Real.cos (ang i k)
    let S (i : I) := w i*Real.sin (ang i k)
    have eq : (∑i,C i)^2+(∑i,S i)^2=∑i,∑j,K i j k := by
      rw [sq,sq,←Finset.sum_add_distrib]
      apply sum_congr rfl; intro i _
      rw [←Finset.sum_add_distrib]
      apply sum_congr rfl; intro j _
      simp only [C,S,K,Real.cos_sub]
      ring
    rw [←eq]
    positivity
  have h : 0 ≤ ∫ k : Ambient, ∑ i, ∑ j, K i j k ∂stdGaussian Ambient :=
    integral_nonneg (fun k => non k)
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ fun j _=>hi i j)] at h
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j),term] at h
  exact h

#print axioms gaussian_finite_pos
#print axioms uniform_chord_integral
#print axioms mellin
#print axioms counterterm
#print axioms fatou_transfer
end SphereCriticalGaussian
