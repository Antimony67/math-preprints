import Campaign.WignerWickCancellation
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Multi-index coefficient formula for the polarized Wick symbol. The
finite box cutoff may be any common bound on individual variable degrees. -/
noncomputable section
namespace WignerWickMultivariate
open Complex Finset WignerWickCancellation
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ordinary multi-index partial derivative of a monomial evaluated at z,
written coordinatewise in falling factorials. -/
def monomialJet (m : ι →₀ ℕ) (α : ι → ℕ) (z : ι → ℂ) : ℂ :=
  ∏ i, (((m i).descFactorial (α i) : ℕ):ℂ)*z i^(m i-α i)

/-- Evaluated ordinary multi-index partial derivative, by the monomial
coefficient formula. -/
def jet (P : MvPolynomial ι ℂ) (α : ι → ℕ) (z : ι → ℂ) : ℂ :=
  ∑ m ∈ P.support, P.coeff m*monomialJet m α z

/-- Polarized inverse Wick symbol. Its diagonal is the real signed sum of
squared partial derivatives in the finite-dimensional Bargmann polynomial. -/
def symbol (N : ℕ) (P Q : MvPolynomial ι ℂ) (z : ι → ℂ) : ℂ :=
  ∑ α ∈ Fintype.piFinset (fun _ : ι => range (N+1)), (∏ i, weight (α i))*jet P α z*conj (jet Q α z)

private theorem pair_tensor (N : ℕ) (m n : ι →₀ ℕ) (z : ι → ℂ) :
    (∑ α ∈ Fintype.piFinset (fun _ : ι => range (N+1)),
      (∏ i, weight (α i))*monomialJet m α z*conj (monomialJet n α z)) =
     ∏ i, pair N (m i) (n i) (z i) := by
  simp_rw [pair_expand]
  rw [Finset.prod_univ_sum]
  apply sum_congr rfl
  intro α _
  simp only [monomialJet,map_prod,map_mul,map_natCast,map_pow,←Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  ring

/-- Factorization of the full differential symbol into one-variable Wick
kernels for pairs of monomials. -/
theorem symbol_expand (N : ℕ) (P Q : MvPolynomial ι ℂ) (z : ι → ℂ) :
    symbol N P Q z = ∑ m ∈ P.support, ∑ n ∈ Q.support,
      (P.coeff m*conj (Q.coeff n))* ∏ i, pair N (m i) (n i) (z i) := by
  unfold symbol jet
  simp_rw [←pair_tensor N _ _ z,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro α _
  ring

omit [DecidableEq ι] in
/-- Evaluation over a finite coordinate set using the full product of powers. -/
theorem eval_expand (P : MvPolynomial ι ℂ) (z : ι→ℂ) :
    MvPolynomial.eval z P=∑ m ∈ P.support, P.coeff m* ∏ i, (z i)^(m i) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply sum_congr rfl
  intro m _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

omit [DecidableEq ι] in
/-- Terms outside the total-degree simplex vanish, even when evaluated using
the convenient rectangular sum. -/
theorem jet_zero_of_totalDegree_lt (P : MvPolynomial ι ℂ) (α : ι→ℕ) (z : ι→ℂ)
    (h : P.totalDegree < ∑ i, α i) : jet P α z = 0 := by
  apply sum_eq_zero
  intro m hm
  have hmdeg := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hmdeg
  have e : ∃ i, m i < α i := by
    by_contra! hn
    have := Finset.sum_le_sum fun i (_ : i∈(univ : Finset ι)) => hn i
    omega
  obtain ⟨i,hi⟩ := e
  have zero : monomialJet m α z=0 := prod_eq_zero (mem_univ i) (by simp [Nat.descFactorial_of_lt hi])
  rw [zero,mul_zero]

/-- The real diagonal symbol, as an explicit sum of squared norms of the
mixed derivatives with the inverse factorial weights. -/
def realSymbol (N : ℕ) (P : MvPolynomial ι ℂ) (z : ι → ℂ) : ℝ :=
  ∑ α ∈ Fintype.piFinset (fun _ : ι => range (N+1)),
    (∏ i, (-1:ℝ)^(α i)/((α i).factorial:ℝ))*‖jet P α z‖^2

theorem ofReal_realSymbol (N : ℕ) (P : MvPolynomial ι ℂ) (z : ι → ℂ) :
    (realSymbol N P z:ℂ) = symbol N P P z := by
  unfold realSymbol symbol
  push_cast
  apply sum_congr rfl
  intro α _
  rw [mul_assoc,Complex.mul_conj,←Complex.sq_norm]
  unfold weight
  push_cast
  rfl

end WignerWickMultivariate
