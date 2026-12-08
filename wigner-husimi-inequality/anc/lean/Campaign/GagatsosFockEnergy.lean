import Campaign.WignerWickHusimi
import Campaign.GagatsosFockGaussianMoments

/-! Finite Fock polynomials, normalized circular Gaussian moments, and the
factorial-weighted number generating function. -/
noncomputable section
namespace GagatsosFockEnergy
open MeasureTheory Complex Finset
open scoped ComplexConjugate

/-- Finite orthogonal families require only integrability of their Gram
entries. All output integrals use the same measure as the assumptions. -/
theorem finite_parseval {U J : Type*} [MeasurableSpace U] [DecidableEq J] (μ : Measure U)
    (s : Finset J) (f : J → U → ℂ) (c : J → ℂ) (w : J → ℝ)
    (hi : ∀ i∈s, ∀ j∈s, Integrable (fun x => f i x * conj (f j x)) μ)
    (he : ∀ i∈s, ∀ j∈s, (∫ x, f i x*conj (f j x) ∂μ) = if i=j then (w i:ℂ) else 0) :
    Integrable (fun x => ‖∑ i∈s,c i*f i x‖^2) μ ∧
      (∫ x, ‖∑ i∈s,c i*f i x‖^2 ∂μ) = ∑ i∈s, ‖c i‖^2*w i := by
  let g := fun x => ‖∑ i∈s,c i*f i x‖^2
  have eq (x : U) : ((g x:ℝ):ℂ) = ∑ i∈s, ∑ j∈s, (c i*conj (c j))*(f i x*conj (f j x)) := by
    dsimp [g]; rw [Complex.sq_norm,←Complex.mul_conj]
    simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; ring
  have cs (i) (iS : i∈s) (j) (jS : j∈s) := (hi i iS j jS).const_mul (c i*conj (c j))
  have ci : Integrable (fun x => ((g x:ℝ):ℂ)) μ := by
    simp_rw [eq]
    exact integrable_finsetSum _ (fun i h => integrable_finsetSum _ (cs i h))
  refine ⟨ci.re.congr (ae_of_all _ fun _ => rfl),?_⟩
  apply Complex.ofReal_injective
  change ((∫ x, g x ∂μ : ℝ):ℂ)=_
  rw [←integral_complex_ofReal]; simp_rw [eq]
  rw [integral_finsetSum _ (fun i h => integrable_finsetSum _ (cs i h)),Complex.ofReal_sum]
  apply sum_congr rfl
  intro i iS
  rw [integral_finsetSum _ (cs i iS),sum_eq_single_of_mem i iS]
  · rw [integral_const_mul,he i iS i iS,ite_eq_left rfl,Complex.mul_conj,Complex.sq_norm,Complex.ofReal_mul]
  · intro j jS e
    rw [integral_const_mul,he i iS j jS,ite_eq_right (Ne.symm e),mul_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The factorial-weighted squared Bargmann coefficients; at b=2 this is the
quadratic form of 2^N, with arbitrary finite polynomial normalization. -/
def energy (P : MvPolynomial ι ℂ) (b : ℝ) : ℝ :=
  ∑ m∈P.support, ‖P.coeff m‖^2 * (b^(∑ i,m i) * ∏ i, ((m i).factorial:ℝ))

private def basis (r : ℝ) (m : ι→₀ℕ) (z : ι→ℂ) : ℂ := ∏ i, ((r:ℂ)*z i)^(m i)

section Frames
variable (μ : Measure ℂ) [IsProbabilityMeasure μ]
variable (hi : ∀ m n : ℕ, Integrable (fun z : ℂ => z^m*conj z^n) μ)
variable (hm : ∀ m n : ℕ, (∫ z : ℂ, z^m*conj z^n ∂μ) = if m=n then (m.factorial:ℂ) else 0)

include hi hm in
/-- Parseval under the circular Gaussian moments, including a real radial
rescaling of each complex coordinate. -/
theorem scaled_parseval_of_moments (P : MvPolynomial ι ℂ) (r : ℝ) :
    let ν := Measure.pi (fun _ : ι => μ)
    let f := fun z : ι→ℂ => MvPolynomial.eval (fun i => (r:ℂ)*z i) P
    Integrable (fun z => ‖f z‖^2) ν ∧ (∫ z, ‖f z‖^2 ∂ν) = energy P (r^2) := by
  intro ν f
  have form (m n : ι→₀ℕ) (z : ι→ℂ) : basis r m z*conj (basis r n z) =
      ∏ i, ((r:ℂ)^((m i)+(n i)))*(z i^(m i)*conj (z i)^(n i)) := by
    simp only [basis,map_prod,map_pow,map_mul,Complex.conj_ofReal,mul_pow,←prod_mul_distrib]
    apply prod_congr rfl; intro i _; rw [pow_add]; ring
  have h1 (m n : ι→₀ℕ) : Integrable (fun z => basis r m z*conj (basis r n z)) ν := by
    simp_rw [form]
    exact Integrable.fintype_prod (fun i => (hi (m i) (n i)).const_mul _)
  have h2 (m n : ι→₀ℕ) : (∫ z, basis r m z*conj (basis r n z) ∂ν)=
      if m=n then (((r^2)^(∑ i,m i)*∏ i, ((m i).factorial:ℝ):ℝ):ℂ) else 0 := by
    simp_rw [form]
    rw [integral_fintype_prod_eq_prod (μ:=fun _ : ι => μ) (fun i (z : ℂ) => ((r:ℂ)^(m i+n i))*(z^(m i)*conj z^(n i)))]
    simp_rw [integral_const_mul,hm]
    by_cases e : m=n
    · subst n; simp only [ite_true,←two_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_prod,Complex.ofReal_natCast]
      rw [prod_mul_distrib,←Finset.prod_pow_eq_pow_sum]
      simp only [pow_mul]
    · obtain ⟨i,h⟩ : ∃ i, m i ≠ n i := by by_contra! h; exact e (Finsupp.ext h)
      rw [ite_eq_right e,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])]
  have ev (z : ι→ℂ) : f z = ∑ m∈P.support,P.coeff m*basis r m z := WignerWickMultivariate.eval_expand P _
  simp_rw [ev]
  exact finite_parseval ν P.support (basis r) P.coeff _ (fun i _ j _ => h1 i j) (fun i _ j _ => h2 i j)

end Frames
/-- Gaussian product probability on complex Bargmann space: each coordinate
has density π⁻¹ exp(-|z|²) with respect to plane Lebesgue measure. -/
abbrev law (ι : Type*) [Fintype ι] : Measure (ι→ℂ) :=
  Measure.pi (fun _ : ι => GagatsosFockGaussianMoments.gauss)

/-- The scaled polynomial's true Gaussian L² integral, for any scale. -/
theorem scaled_parseval (P : MvPolynomial ι ℂ) (r : ℝ) :
    let f := fun z : ι→ℂ => MvPolynomial.eval (fun i => (r:ℂ)*z i) P
    Integrable (fun z => ‖f z‖^2) (law ι) ∧ (∫ z, ‖f z‖^2 ∂law ι) = energy P (r^2) :=
  scaled_parseval_of_moments _ GagatsosFockGaussianMoments.mixed_integrable GagatsosFockGaussianMoments.mixed P r

/-- Cauchy--Schwarz on a probability space in the square-integrable form
used for both the Husimi amplitude and the conditional Wick symbol. -/
theorem probability_cauchy {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    (u : U → ℝ) (hm : AEStronglyMeasurable u μ) (hi : Integrable (fun x => (u x)^2) μ) :
    Integrable u μ ∧ (∫ x, u x ∂μ)^2 ≤ (∫ x, (u x)^2 ∂μ) := by
  have hu : MemLp u 2 μ := (memLp_two_iff_integrable_sq_norm hm).mpr (by simpa only [Real.norm_eq_abs,sq_abs] using hi)
  have ui : Integrable u μ := hu.integrable (by norm_num)
  let m := ∫ x,u x ∂μ
  have non : 0 ≤ ∫ x, (u x-m)^2 ∂μ := integral_nonneg (fun x => sq_nonneg (u x-m))
  have e (x : U) : (u x-m)^2=(u x)^2-(2*m)*u x+m^2 := by ring
  simp_rw [e] at non
  have hj : Integrable (fun x => u x^2-2*m*u x) μ := hi.sub (ui.const_mul (2*m))
  rw [integral_add hj (integrable_const (m^2)),integral_sub hi (ui.const_mul (2*m)),
    integral_const_mul,integral_const,probReal_univ,one_smul] at non
  exact ⟨ui,by change m^2 ≤ _; change 0≤(∫ x,(u x)^2 ∂μ)-(2*m)*m+m^2 at non; linarith⟩

/-- In hbar=1 Bargmann coordinates the sharp Husimi quantity B is the square
of this Gaussian first moment. At scale √2 the right side is <2^N>. -/
theorem husimi_energy (P : MvPolynomial ι ℂ) :
    let f := fun z : ι→ℂ => MvPolynomial.eval (fun i => (Real.sqrt 2:ℂ)*z i) P
    Integrable (fun z => ‖f z‖) (law ι) ∧ (∫ z, ‖f z‖ ∂law ι)^2 ≤ energy P 2 := by
  intro f
  have cf : Continuous f := by
    dsimp [f]
    induction P using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.eval_C]; exact continuous_const
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp => simp only [map_mul,MvPolynomial.eval_X]; exact hp.mul (by fun_prop)
  obtain ⟨hi,he⟩ := scaled_parseval P (Real.sqrt 2)
  rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at he
  obtain ⟨hu,h⟩ := probability_cauchy (law ι) (fun z => ‖f z‖) cf.norm.aestronglyMeasurable hi
  exact ⟨hu,h.trans_eq he⟩

end GagatsosFockEnergy

