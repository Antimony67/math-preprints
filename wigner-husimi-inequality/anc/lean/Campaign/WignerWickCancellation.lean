import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite Taylor and binomial algebra of the Gaussian average of the Wick
symbol. All coefficients and degree cutoffs are explicit. -/
noncomputable section
namespace WignerWickCancellation
open Complex Polynomial Finset
open scoped ComplexConjugate

/-- Weight of order k in the inverse Gaussian smoothing. -/
def weight (k : ℕ) : ℂ := (-1)^k/(k.factorial:ℂ)

/-- Circular complex Gaussian monomial moment, normalized to unit mass. -/
def moment (m n : ℕ) : ℂ := if m=n then (m.factorial:ℂ) else 0

private lemma diagonal (m k : ℕ) :
    weight k * m.descFactorial k * m.descFactorial k * (m-k).factorial =
      (m.factorial:ℂ) * ((-1:ℂ)^k * m.choose k) := by
  by_cases hk : k ≤ m
  · have hf : ((m-k).factorial:ℂ) * m.descFactorial k = m.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial hk
    have hc : (m.descFactorial k:ℂ) = k.factorial * (m.choose k:ℂ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m k
    rw [show weight k * m.descFactorial k * m.descFactorial k * (m-k).factorial =
      (weight k * m.descFactorial k) * (((m-k).factorial:ℂ) * m.descFactorial k) by ring,hf,hc]
    unfold weight
    have hn : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    field_simp
  · simp [Nat.descFactorial_of_lt (by omega : m<k),Nat.choose_eq_zero_of_lt (by omega : m<k)]

/-- The Wick polynomial of a pair of powers has zero normalized mean,
except for the constant pair. Valid for every cutoff above both degrees. -/
theorem cancellation (N m n : ℕ) (hm : m≤N) :
    (∑ k ∈ range (N+1), weight k * m.descFactorial k * n.descFactorial k * moment (m-k) (n-k)) =
      (0:ℂ)^m * (0:ℂ)^n := by
  by_cases he : m=n
  · subst n
    simp_rw [moment,ite_true,diagonal,← Finset.mul_sum]
    have cut : (∑ k ∈ range (m+1), (-1:ℂ)^k*m.choose k) =
        ∑ k ∈ range (N+1), (-1:ℂ)^k*m.choose k := by
      apply sum_subset_zero_on_sdiff (range_mono (by omega))
      · intro k hk
        simp only [mem_sdiff,mem_range] at hk
        simp [Nat.choose_eq_zero_of_lt (by omega : m<k)]
      · simp
    rw [←cut]
    by_cases h : m=0
    · simp [h]
    · have hs : (∑ k ∈ range (m+1), (-1:ℂ)^k*m.choose k)=0 := by
        exact_mod_cast Int.alternating_sum_range_choose_of_ne h
      simp [hs,zero_pow h]
  · have zero (k : ℕ) : weight k * m.descFactorial k * n.descFactorial k * moment (m-k) (n-k) = 0 := by
      by_cases hkm : m<k
      · simp [Nat.descFactorial_of_lt hkm]
      by_cases hkn : n<k
      · simp [Nat.descFactorial_of_lt hkn]
      simp [moment,show m-k≠n-k by omega]
    simp only [zero,sum_const_zero]
    by_cases a : m=0
    · simp [a,zero_pow (by omega : n≠0)]
    · simp [zero_pow a]

/-- Exact polarized symbol. With Q=P its values are real. -/
def cross (N : ℕ) (P Q : ℂ[X]) (z : ℂ) : ℂ :=
  ∑ k ∈ range (N+1), weight k * (derivative^[k] P).eval z * conj ((derivative^[k] Q).eval z)

/-- Single monomial pair in the symbol, suitable for tensor products. -/
def pair (N m n : ℕ) (z : ℂ) : ℂ := cross N (X^m) (X^n) z

theorem pair_expand (N m n : ℕ) (z : ℂ) : pair N m n z = ∑ k ∈ range (N+1),
    (weight k*m.descFactorial k*n.descFactorial k)*(z^(m-k)*(conj z)^(n-k)) := by
  unfold pair cross
  apply sum_congr rfl
  intro k _
  simp only [iterate_derivative_X_pow_eq_natCast_mul,eval_mul,eval_natCast,eval_pow,eval_X,map_mul,map_pow,map_natCast]
  ring

private lemma derivative_eval (N k : ℕ) (P : ℂ[X]) (hp : P.natDegree≤N) (z : ℂ) :
    (derivative^[k] P).eval z = ∑ m ∈ range (N+1), P.coeff m * (derivative^[k] (X^m:ℂ[X])).eval z := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (by omega : P.natDegree<N+1)]
  simp [iterate_derivative_sum,eval_finsetSum,iterate_derivative_C_mul]

theorem cross_expand (N : ℕ) (P Q : ℂ[X]) (hp : P.natDegree≤N) (hq : Q.natDegree≤N) (z : ℂ) :
    cross N P Q z = ∑ m ∈ range (N+1), ∑ n ∈ range (N+1), P.coeff m*conj (Q.coeff n)*pair N m n z := by
  unfold cross pair
  unfold cross
  simp_rw [derivative_eval N _ P hp,derivative_eval N _ Q hq,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  congr 1
  funext n
  apply sum_congr rfl
  intro k _
  ring

private lemma derivative_taylor (P : ℂ[X]) (b : ℂ) (k : ℕ) :
    derivative^[k] (taylor b P) = taylor b (derivative^[k] P) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',taylor_apply,derivative_comp]; simp [taylor_apply]

theorem cross_translate (N : ℕ) (P Q : ℂ[X]) (b z : ℂ) :
    cross N (taylor b P) (taylor b Q) z = cross N P Q (b+z) := by
  unfold cross
  simp_rw [derivative_taylor]
  simp [taylor_apply,eval_comp,add_comm]

end WignerWickCancellation
