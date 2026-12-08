import Campaign.GagatsosWickMoyal
import Campaign.GagatsosGaussianSum
import Campaign.WignerWickOrthogonal

/-! Dimension-free energy endpoint for finite Wigner--Bargmann polynomials.
The Wigner L¹ weight is a sum of two independent standard circular Gaussians.
Conditioning on one summand reduces the estimate to a translated Moyal isometry. -/
noncomputable section
namespace GagatsosWickEnergy
open Complex MeasureTheory Finset WignerWickMultivariate GagatsosFockEnergy GagatsosWickMoyal
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem orthogonal (N : ℕ) : OneMode N := by
  intro m n k l hm _ hk _
  exact ⟨WignerWickOrthogonal.integrable_product N m n N k l hm hk, by
    simpa only [Nat.cast_mul] using WignerWickOrthogonal.orthogonal N m n k l hm hk⟩

theorem moyal (N : ℕ) (P Q : MvPolynomial ι ℂ) (hp : P.totalDegree≤N) (hq : Q.totalDegree≤N) :
    Integrable (fun z => ‖symbol N P Q z‖^2) (law ι) ∧
     (∫ z, ‖symbol N P Q z‖^2 ∂law ι)=energy P 1*energy Q 1 :=
  tensor_moyal_of_orthogonal N (orthogonal N) P Q hp hq

omit [Fintype ι] [DecidableEq ι] in
private lemma cont_eval (P : MvPolynomial ι ℂ) : Continuous (fun z : ι→ℂ => MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,MvPolynomial.eval_X]; exact hp.mul (continuous_apply i)

private lemma cont_symbol (N : ℕ) (P Q : MvPolynomial ι ℂ) : Continuous (symbol N P Q) := by
  unfold symbol jet monomialJet; fun_prop

omit [DecidableEq ι] in
private lemma sum_law (f : (ι→ℂ) → ℝ) (hc : Continuous f) :
    let d := fun z : ι→ℂ => fun i => (Real.sqrt 2:ℂ)*z i
    let ν := law ι
    (Integrable (fun p : (ι→ℂ) × (ι→ℂ) => f (p.1+p.2)) (ν.prod ν) ↔ Integrable (fun z => f (d z)) ν) ∧
     (∫ p : (ι→ℂ) × (ι→ℂ), f (p.1+p.2) ∂ν.prod ν) = ∫ z, f (d z) ∂ν := by
  intro d ν
  let s := fun p : (ι→ℂ) × (ι→ℂ) => p.1+p.2
  have gs : Measurable s := by unfold s; fun_prop
  have gd : Measurable d := by unfold d; fun_prop
  have me : Measure.map s (ν.prod ν)=Measure.map d ν := GagatsosGaussianSum.gaussian_sum
  refine ⟨?_,?_⟩
  · change Integrable (f ∘ s) _ ↔ Integrable (f ∘ d) _
    rw [← integrable_map_measure hc.aestronglyMeasurable gs.aemeasurable,me,integrable_map_measure hc.aestronglyMeasurable gd.aemeasurable]
  · change (∫ p, f (s p) ∂ν.prod ν) = _
    rw [←integral_map gs.aemeasurable hc.aestronglyMeasurable,me,integral_map gd.aemeasurable hc.aestronglyMeasurable]

private theorem shifted_bound (N : ℕ) (P Q : MvPolynomial ι ℂ) (hp : P.totalDegree≤N) (hq : Q.totalDegree≤N) (y : ι→ℂ) :
    let ν := law ι
    Integrable (fun x => ‖symbol N P Q (x+y)‖) ν ∧
      (∫ x, ‖symbol N P Q (x+y)‖ ∂ν) ≤
        Real.sqrt (∫ x, ‖MvPolynomial.eval (x+y) P‖^2 ∂ν)*Real.sqrt (∫ x, ‖MvPolynomial.eval (x+y) Q‖^2 ∂ν) := by
  intro ν
  have ms := moyal N (translate y P) (translate y Q) ((degree_translate_le ..).trans hp) ((degree_translate_le ..).trans hq)
  simp_rw [symbol_translate] at ms
  have p (T : MvPolynomial ι ℂ) : energy (translate y T) 1 = ∫ x, ‖MvPolynomial.eval (x+y) T‖^2 ∂ν := by
    have e := (scaled_parseval (translate y T) 1).2
    simpa only [one_pow,Complex.ofReal_one,one_mul,eval_translate] using e.symm
  rw [p,p] at ms
  have f : Continuous (fun x : ι→ℂ => ‖symbol N P Q (x+y)‖) := ((cont_symbol N P Q).comp (continuous_id.add continuous_const)).norm
  obtain ⟨hi,h⟩ := probability_cauchy ν _ f.aestronglyMeasurable ms.1
  refine ⟨hi,?_⟩
  apply (sq_le_sq₀ (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  exact h.trans_eq ms.2

private theorem sqrt_holder {U : Type*} [MeasurableSpace U] (μ : Measure U) (f g : U→ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (pf : ∀x,0≤f x) (pg : ∀x,0≤g x) :
    Integrable (fun x => Real.sqrt (f x) * Real.sqrt (g x)) μ ∧
    (∫ x, Real.sqrt (f x)*Real.sqrt (g x) ∂μ) ≤ Real.sqrt (∫x,f x ∂μ)*Real.sqrt (∫x,g x ∂μ) := by
  have lp (F : U → ℝ) (hi : Integrable F μ) (p : ∀x, 0≤F x) : MemLp (fun x => Real.sqrt (F x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hi.1)).mpr
    simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (p _)] using hi
  have ht : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have H := integral_mul_norm_le_Lp_mul_Lq ht
    (by simpa using lp f hf pf : MemLp (fun x => Real.sqrt (f x)) (ENNReal.ofReal 2) μ)
    (by simpa using lp g hg pg : MemLp (fun x => Real.sqrt (g x)) (ENNReal.ofReal 2) μ)
  refine ⟨(lp f hf pf).integrable_mul (lp g hg pg),?_⟩
  simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.rpow_two,Real.sq_sqrt (pf _),Real.sq_sqrt (pg _)] at H
  simpa only [←Real.sqrt_eq_rpow] using H

/-- Critical logarithmic photon weight, in polarized Bargmann form. The
Wigner variation is integrated against the true variance-two circular
Gaussian. Both coefficients use <2^N> with the vacuum area convention. -/
theorem critical_cross (N : ℕ) (P Q : MvPolynomial ι ℂ) (hp : P.totalDegree≤N) (hq : Q.totalDegree≤N) :
    let f := fun z : ι→ℂ => ‖symbol N P Q (fun i => (Real.sqrt 2:ℂ)*z i)‖
    Integrable f (law ι) ∧ (∫ z, f z ∂law ι) ≤ Real.sqrt (energy P 2)*Real.sqrt (energy Q 2) := by
  intro f
  let ν := law ι
  let D (T : MvPolynomial ι ℂ) (p : (ι→ℂ) × (ι→ℂ)) := ‖MvPolynomial.eval (p.2+p.1) T‖^2
  let V (T : MvPolynomial ι ℂ) (y : ι→ℂ) := ∫x, D T (y,x) ∂ν
  let E := fun p : (ι→ℂ) × (ι→ℂ) => ‖symbol N P Q (p.2+p.1)‖
  have dint (T : MvPolynomial ι ℂ) : Integrable (D T) (ν.prod ν) ∧ (∫z,D T z ∂ν.prod ν) = energy T 2 := by
    obtain ⟨equiv,eq⟩ := sum_law (fun v : ι→ℂ => ‖MvPolynomial.eval v T‖^2) ((cont_eval T).norm.pow 2)
    obtain ⟨m,e⟩ := scaled_parseval T (Real.sqrt 2)
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at e
    simpa only [D,add_comm] using And.intro (equiv.mpr m) (eq.trans e)
  have value (T : MvPolynomial ι ℂ) : (∫y,V T y ∂ν)=energy T 2 :=
    (integral_prod _ (dint T).1).symm.trans (dint T).2
  have vp (T : MvPolynomial ι ℂ) (y : ι→ℂ) : 0≤V T y := integral_nonneg fun _ => sq_nonneg _
  have H := sqrt_holder ν (V P) (V Q) (dint P).1.integral_prod_left (dint Q).1.integral_prod_left (vp P) (vp Q)
  have cE : Continuous E := ((cont_symbol N P Q).comp (continuous_snd.add continuous_fst)).norm
  have cond (y : ι→ℂ) : Integrable (fun x => E (y,x)) ν ∧
      (∫x,E (y,x) ∂ν) ≤ Real.sqrt (V P y)*Real.sqrt (V Q y) := shifted_bound N P Q hp hq y
  have ie : Integrable E (ν.prod ν) := by
    apply (integrable_prod_iff cE.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun y => (cond y).1),?_⟩
    have im : AEStronglyMeasurable (fun y => ∫x,E (y,x) ∂ν) ν :=
      (cE.stronglyMeasurable.integral_prod_right' (ν:=ν)).aestronglyMeasurable
    have iu : Integrable (fun y => ∫x,E (y,x) ∂ν) ν := H.1.mono' im (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
      exact (cond y).2)
    simpa only [E,Real.norm_of_nonneg (norm_nonneg _)] using iu
  have estimate : (∫p,E p ∂ν.prod ν) ≤ Real.sqrt (energy P 2)*Real.sqrt (energy Q 2) := by
    rw [integral_prod _ ie]
    refine (integral_mono ie.integral_prod_left H.1 (fun y => (cond y).2)).trans ?_
    simpa only [value] using H.2
  obtain ⟨equiv,eq⟩ := sum_law (fun z => ‖symbol N P Q z‖) (cont_symbol N P Q).norm
  have h : Integrable f ν := equiv.mp (by simpa only [E,add_comm] using ie)
  refine ⟨h,?_⟩
  rw [←eq]
  simpa only [E,add_comm] using estimate

/-- The variation of the real diagonal Wigner polynomial at variance two is
bounded by the exponential photon moment, uniformly in the mode number. -/
theorem critical_wigner (P : MvPolynomial ι ℂ) :
    let F := fun z : ι→ℂ => |realSymbol P.totalDegree P (fun i => (Real.sqrt 2:ℂ)*z i)|
    Integrable F (law ι) ∧ (∫z, F z ∂law ι)≤energy P 2 := by
  have h := critical_cross P.totalDegree P P le_rfl le_rfl
  have hn : 0≤energy P 2 := by unfold energy; positivity
  simpa only [← ofReal_realSymbol,Complex.norm_real,Real.norm_eq_abs,Real.mul_self_sqrt hn] using h

end GagatsosWickEnergy
