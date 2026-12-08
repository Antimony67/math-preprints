import Campaign.WignerWickDerivatives
import Campaign.WignerComplexGaussianMoments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Complex.Basic

/-! Exact finite Gaussian smoothing of the polarized inverse Wick symbol. -/
noncomputable section
namespace WignerWickHusimi
open MeasureTheory Polynomial Complex Finset WignerWickCancellation
open scoped ComplexConjugate

def density (z : ℂ) : ℂ := (Real.exp (-‖z‖^2):ℝ)

section Scalar
variable (hi : ∀ m n : ℕ, Integrable (fun z : ℂ => density z*z^m*conj z^n))
variable (hm : ∀ m n : ℕ, (∫ z : ℂ, density z*z^m*conj z^n) = (Real.pi:ℂ)*moment m n)

private theorem weighted_pair (N m n : ℕ) (z : ℂ) :
    density z*pair N m n z = ∑ k ∈ range (N+1),
    (weight k*m.descFactorial k*n.descFactorial k)*(density z*z^(m-k)*conj z^(n-k)) := by
  rw [pair_expand,Finset.mul_sum]
  apply sum_congr rfl
  intro k _; ring

include hi in
private theorem integrable_pair (N m n : ℕ) : Integrable (fun z : ℂ => density z*pair N m n z) := by
  simp_rw [weighted_pair]
  exact integrable_finsetSum _ (fun k _ => (hi (m-k) (n-k)).const_mul _)

include hi hm in
private theorem mean_pair (N m n : ℕ) (h : m≤N) :
    (∫ z : ℂ, density z*pair N m n z) = (Real.pi:ℂ)*(0:ℂ)^m*(0:ℂ)^n := by
  simp_rw [weighted_pair]
  rw [integral_finsetSum _ (fun k _ => (hi (m-k) (n-k)).const_mul _)]
  simp_rw [integral_const_mul,hm]
  calc
    _ = (Real.pi:ℂ) * ∑ k ∈ range (N+1), weight k*m.descFactorial k*n.descFactorial k*moment (m-k) (n-k) := by
      rw [Finset.mul_sum]; apply sum_congr rfl; intro k _; ring
    _ = _ := by rw [cancellation N m n h]; ring

private theorem weighted_cross (N : ℕ) (P Q : ℂ[X]) (hp : P.natDegree≤N) (hq : Q.natDegree≤N) (z : ℂ) :
    density z * cross N P Q z = ∑ m ∈ range (N+1), ∑ n ∈ range (N+1),
      (P.coeff m*conj (Q.coeff n))*(density z*pair N m n z) := by
  rw [cross_expand N P Q hp hq]
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl; intro _ _
  apply sum_congr rfl; intro _ _; ring

include hi hm in
private theorem center (N : ℕ) (P Q : ℂ[X]) (hp : P.natDegree≤N) (hq : Q.natDegree≤N) :
    Integrable (fun z : ℂ => density z*cross N P Q z) ∧
    (∫ z : ℂ, density z*cross N P Q z) = (Real.pi:ℂ)*P.eval 0*conj (Q.eval 0) := by
  simp_rw [weighted_cross N P Q hp hq]
  have ht (m n : ℕ) := (integrable_pair hi N m n).const_mul (P.coeff m*conj (Q.coeff n))
  constructor
  · exact integrable_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ => ht m n))
  rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ => ht m n))]
  calc
    _ = ∑ m ∈ range (N+1), ∑ n ∈ range (N+1), (P.coeff m*conj (Q.coeff n))*((Real.pi:ℂ)*0^m*0^n) := by
      apply sum_congr rfl; intro m mN
      rw [integral_finsetSum _ (fun n _ => ht m n)]
      simp_rw [integral_const_mul,mean_pair hi hm N m _ (by simpa using mN)]
    _ = _ := by
      rw [sum_eq_single 0]
      · rw [sum_eq_single 0]
        · simp [← coeff_zero_eq_eval_zero]; ring
        · intro n _ hn; simp [zero_pow hn]
        · simp
      · intro m _ hm; simp [zero_pow hm]
      · simp

include hi hm in
/-- Gaussian convolution for arbitrarily high ordinary polynomials and any
center, including every derivative up to the common cutoff. -/
theorem scalar_of_moments (N : ℕ) (P Q : ℂ[X]) (hp : P.natDegree≤N) (hq : Q.natDegree≤N) (b : ℂ) :
    Integrable (fun z : ℂ => density z*cross N P Q (b+z)) ∧
    (∫ z : ℂ, density z*cross N P Q (b+z)) = (Real.pi:ℂ)*P.eval b*conj (Q.eval b) := by
  simpa only [cross_translate,taylor_eval,zero_add] using center hi hm N (taylor b P) (taylor b Q)
    (by simpa only [natDegree_taylor] using hp) (by simpa only [natDegree_taylor] using hq)

end Scalar
section Multi
open WignerWickMultivariate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (hi : ∀ m n : ℕ, Integrable (fun z : ℂ => density z*z^m*conj z^n))
variable (hm : ∀ m n : ℕ, (∫ z : ℂ, density z*z^m*conj z^n) = (Real.pi:ℂ)*moment m n)

def productDensity (z : ι → ℂ) : ℂ := ∏ i, density (z i)

private theorem weighted_symbol (N : ℕ) (P Q : MvPolynomial ι ℂ) (z b : ι→ℂ) :
    productDensity z * symbol N P Q (b+z) = ∑ m ∈ P.support, ∑ n ∈ Q.support,
      (P.coeff m*conj (Q.coeff n))* ∏ i, (density (z i)*pair N (m i) (n i) (b i+z i)) := by
  rw [symbol_expand]
  simp_rw [Finset.mul_sum]
  apply sum_congr rfl; intro m _
  apply sum_congr rfl; intro n _
  rw [productDensity,Finset.prod_mul_distrib]
  simp only [Pi.add_apply]
  ring

include hi hm in
/-- Polarized multidimensional identity at every complex center. The right
side includes π^d because the integral uses ordinary Lebesgue measure. -/
theorem multi_of_moments (N : ℕ) (P Q : MvPolynomial ι ℂ) (hp : P.totalDegree≤N)
    (hq : Q.totalDegree≤N) (b : ι→ℂ) :
    Integrable (fun z : ι→ℂ => productDensity z*symbol N P Q (b+z)) ∧
    (∫ z : ι→ℂ, productDensity z*symbol N P Q (b+z)) =
      (Real.pi:ℂ)^(Fintype.card ι)*MvPolynomial.eval b P*conj (MvPolynomial.eval b Q) := by
  have cut {T : MvPolynomial ι ℂ} {m : ι→₀ℕ} (hT : T.totalDegree≤N) (h : m∈T.support) (i : ι) : m i≤N :=
    ((MvPolynomial.le_degreeOf_of_mem_support i h).trans (T.degreeOf_le_totalDegree i)).trans hT
  have each {m n : ι→₀ℕ} (h₁ : m∈P.support) (h₂ : n∈Q.support) (i : ι) :
      Integrable (fun z : ℂ => density z * pair N (m i) (n i) (b i+z)) ∧
      (∫ z : ℂ, density z * pair N (m i) (n i) (b i+z)) = (Real.pi:ℂ)*(b i)^(m i)*conj ((b i)^(n i)) := by
    simpa only [pair,eval_pow,eval_X] using scalar_of_moments hi hm N (X^(m i)) (X^(n i))
      (by simpa only [natDegree_X_pow] using cut hp h₁ i) (by simpa only [natDegree_X_pow] using cut hq h₂ i) (b i)
  have hint (m) (h₁ : m∈P.support) (n) (h₂ : n∈Q.support) :
      Integrable (fun z : ι → ℂ => (P.coeff m*conj (Q.coeff n))* ∏ i, (density (z i)*pair N (m i) (n i) (b i+z i))) :=
    (Integrable.fintype_prod (μ:=fun _ : ι => volume) (fun i => (each h₁ h₂ i).1)).const_mul (P.coeff m*conj (Q.coeff n))
  simp_rw [weighted_symbol]
  constructor
  · exact integrable_finsetSum _ (fun m h₁ => integrable_finsetSum _ (hint m h₁))
  rw [integral_finsetSum _ (fun m h₁ => integrable_finsetSum _ (hint m h₁))]
  rw [eval_expand,eval_expand,map_sum]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro m h₁
  rw [integral_finsetSum _ (hint m h₁)]
  apply sum_congr rfl
  intro n h₂
  rw [integral_const_mul,integral_fintype_prod_volume_eq_prod (E:=fun _ : ι => ℂ) (fun i z => density z*pair N (m i) (n i) (b i+z))]
  simp_rw [(each h₁ h₂ _).2,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,map_mul,map_prod]
  ring

end Multi
private theorem gaussian_moments (m n : ℕ) : (∫ z : ℂ, density z*z^m*conj z^n) = (Real.pi:ℂ)*moment m n := by
  rw [show (∫ z : ℂ, density z*z^m*conj z^n) = _ from WignerComplexGaussianMoments.mixed_moment m n]
  by_cases h : m=n <;> simp [moment,h]

/-- One-mode Gaussian smoothing in ordinary polynomial derivative notation. -/
theorem scalar_integral (N : ℕ) (P Q : ℂ[X]) (hp : P.natDegree≤N) (hq : Q.natDegree≤N) (b : ℂ) :
    Integrable (fun z : ℂ => density z*cross N P Q (b+z)) ∧
    (∫ z : ℂ, density z*cross N P Q (b+z)) = (Real.pi:ℂ)*P.eval b*conj (Q.eval b) :=
  scalar_of_moments WignerComplexGaussianMoments.integrable_mixed_moment gaussian_moments N P Q hp hq b

open WignerWickMultivariate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exact polarized Wick integral on the whole finite-dimensional
complex space, for all centers and all finite polynomial degrees. -/
theorem polarized_integral (N : ℕ) (P Q : MvPolynomial ι ℂ) (hp : P.totalDegree≤N)
    (hq : Q.totalDegree≤N) (b : ι→ℂ) :
    Integrable (fun z : ι→ℂ => productDensity z*symbol N P Q (b+z)) ∧
    (∫ z : ι→ℂ, productDensity z*symbol N P Q (b+z)) =
      (Real.pi:ℂ)^(Fintype.card ι)*MvPolynomial.eval b P*conj (MvPolynomial.eval b Q) :=
  multi_of_moments WignerComplexGaussianMoments.integrable_mixed_moment gaussian_moments N P Q hp hq b

/-- The circular complex Gaussian probability density on the coordinate space. -/
def gaussianDensity (z : ι→ℂ) : ℝ := (Real.pi^(Fintype.card ι))⁻¹*Real.exp (-(∑ i, ‖z i‖^2))

/-- The normalized, real-valued Gaussian average of the true signed
derivative symbol is exactly the squared modulus of the polynomial. -/
theorem gaussian_average (P : MvPolynomial ι ℂ) (b : ι→ℂ) :
    Integrable (fun z : ι→ℂ => gaussianDensity z*realSymbol P.totalDegree P (b+z)) ∧
    (∫ z : ι→ℂ, gaussianDensity z*realSymbol P.totalDegree P (b+z))=‖MvPolynomial.eval b P‖^2 := by
  obtain ⟨hI,he⟩ := polarized_integral P.totalDegree P P le_rfl le_rfl b
  let g := fun z : ι→ℂ => Real.exp (-(∑ i, ‖z i‖^2))*realSymbol P.totalDegree P (b+z)
  have form : (fun z : ι→ℂ => productDensity z*symbol P.totalDegree P P (b+z)) = fun z => ((g z:ℝ):ℂ) := by
    funext z
    simp only [productDensity,density,←Complex.ofReal_prod,←Real.exp_sum,Finset.sum_neg_distrib,
      ←ofReal_realSymbol,←Complex.ofReal_mul,g]
  rw [form] at hI
  change (∫ z, (fun z : ι→ℂ => productDensity z*symbol P.totalDegree P P (b+z)) z) = _ at he
  rw [form,integral_complex_ofReal,mul_assoc,Complex.mul_conj,←Complex.sq_norm] at he
  have hMp : (∫ z, g z) = Real.pi^(Fintype.card ι)*‖MvPolynomial.eval b P‖^2 := by exact_mod_cast he
  have hi : Integrable g := hI.re.congr (ae_of_all _ fun _ => rfl)
  have eq : (fun z : ι→ℂ => gaussianDensity z*realSymbol P.totalDegree P (b+z)) =
      (fun z => (Real.pi^(Fintype.card ι))⁻¹*g z) := by funext z; unfold gaussianDensity; dsimp [g]; ring
  change Integrable (fun z : ι→ℂ => gaussianDensity z*realSymbol P.totalDegree P (b+z)) volume ∧ (∫ z : ι→ℂ, (fun z => gaussianDensity z*realSymbol P.totalDegree P (b+z)) z)=_
  rw [eq]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,hMp,inv_mul_cancel_left₀ (by positivity)]

end WignerWickHusimi


