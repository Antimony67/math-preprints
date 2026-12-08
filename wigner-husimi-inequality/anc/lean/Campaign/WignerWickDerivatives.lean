import Campaign.WignerWickMultivariate
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Equality of the coefficient jet in the Wick symbol with actual iterated
polynomial partial derivatives. The order of the coordinate list is arbitrary. -/
noncomputable section
namespace WignerWickMultivariate
open MvPolynomial Complex Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ordered coordinate partial differentiation. -/
def differentiate : List ι → MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ
  | [] => LinearMap.id
  | i::l => (pderiv i).toLinearMap.comp (differentiate l)

private def counts (l : List ι) : ι →₀ ℕ := (l : Multiset ι).toFinsupp
omit [Fintype ι] in
private lemma counts_apply (l : List ι) (j : ι) : counts l j = l.count j := by simp [counts,Multiset.toFinsupp_apply]

omit [Fintype ι] in
private theorem order_cons (i : ι) (l : List ι) : counts (i::l)=counts l+Finsupp.single i 1 := by
  ext j
  by_cases h : j=i
  · subst j; simp [counts_apply]
  · simp [counts_apply,Ne.symm h]

private theorem factors_cons (m : ι →₀ ℕ) (l : List ι) (i : ι) :
    (∏ j, ((m j).descFactorial (l.count j):ℂ))*(m i-l.count i:ℕ) =
    ∏ j, ((m j).descFactorial ((i::l).count j):ℂ) := by
  classical
  rw [← Finset.prod_erase_mul _ _ (mem_univ i),← Finset.prod_erase_mul _ (fun j => ((m j).descFactorial ((i::l).count j):ℂ)) (mem_univ i)]
  have h : (∏ j ∈ univ.erase i, ((m j).descFactorial (l.count j):ℂ)) =
      ∏ j ∈ univ.erase i, ((m j).descFactorial ((i::l).count j):ℂ) := by
    apply prod_congr rfl
    intro j hj
    simp [(ne_of_mem_erase hj).symm]
  rw [h,mul_assoc]
  congr 1
  simp [Nat.descFactorial_succ,mul_comm]

private theorem differentiate_monomial (m : ι →₀ ℕ) (r : ℂ) (l : List ι) :
    differentiate l (monomial m r) = monomial (m-counts l)
      (r*∏ i, ((m i).descFactorial (l.count i):ℂ)) := by
  induction l with
  | nil => simp [differentiate,counts]
  | cons i l ih =>
    change pderiv i (differentiate l _) = _
    rw [ih,pderiv_monomial,order_cons,tsub_add_eq_tsub_tsub]
    congr 1
    rw [mul_assoc,←factors_cons]
    simp [Finsupp.tsub_apply,counts_apply]

/-- Formal evaluation of a true repeated derivative, with multiplicities
read from the list. -/
theorem eval_differentiate (P : MvPolynomial ι ℂ) (l : List ι) (z : ι→ℂ) :
    MvPolynomial.eval z (differentiate l P) = jet P (fun i => l.count i) z := by
  conv_lhs => rw [P.as_sum]
  simp only [map_sum,differentiate_monomial,eval_monomial,jet,monomialJet]
  apply sum_congr rfl
  intro m _
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),prod_mul_distrib,mul_assoc]
  simp [Finsupp.tsub_apply,counts_apply]

/-- Each nonnegative multi-index is realized by ordinary polynomial partials,
with exactly the prescribed number of appearances of each coordinate. -/
theorem jet_as_derivative (α : ι → ℕ) : ∃ l : List ι, (∀ i, l.count i = α i) ∧
    ∀ (P : MvPolynomial ι ℂ) z, jet P α z = MvPolynomial.eval z (differentiate l P) := by
  let m := Finsupp.equivFunOnFinite.symm α
  let l := m.toMultiset.toList
  have count (i : ι) : l.count i = α i := by
    dsimp [l]
    rw [←Multiset.coe_count,Multiset.coe_toList,Finsupp.count_toMultiset]
    exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply α) i
  refine ⟨l,count,fun P z => ?_⟩
  rw [eval_differentiate,show (fun i => l.count i) = α from funext count]

end WignerWickMultivariate
