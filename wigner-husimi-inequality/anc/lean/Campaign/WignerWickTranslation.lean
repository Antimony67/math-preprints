import Campaign.WignerWickDerivatives

/-! Translation covariance of the finite polarized Wick symbol. -/
noncomputable section
namespace WignerWickMultivariate
open Complex MvPolynomial Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def translate (y : ι→ℂ) : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  aeval (fun i => X i+C (y i))

omit [Fintype ι] [DecidableEq ι] in
theorem eval_translate (P : MvPolynomial ι ℂ) (y z : ι→ℂ) :
    eval z (translate y P) = eval (z+y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [translate]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp]; simp [translate]

omit [Fintype ι] in
private theorem pderiv_translate (P : MvPolynomial ι ℂ) (y : ι→ℂ) (j : ι) :
    pderiv j (translate y P) = translate y (pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [translate]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,hp]
    simp only [translate,aeval_X,map_add,pderiv_C,add_zero,pderiv_X,Pi.single_apply]
    split_ifs <;> simp

omit [Fintype ι] in
private theorem differentiate_translate (P : MvPolynomial ι ℂ) (y : ι→ℂ) (l : List ι) :
    differentiate l (translate y P)=translate y (differentiate l P) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [differentiate,LinearMap.comp_apply,Derivation.coeFn_coe,ih,pderiv_translate]

theorem jet_translate (P : MvPolynomial ι ℂ) (y z : ι→ℂ) (k : ι → ℕ) :
    jet (translate y P) k z = jet P k (z+y) := by
  obtain ⟨l,_,h⟩ := jet_as_derivative k
  rw [h,h,differentiate_translate,eval_translate]

theorem symbol_translate (N : ℕ) (P Q : MvPolynomial ι ℂ) (y z : ι→ℂ) :
    symbol N (translate y P) (translate y Q) z = symbol N P Q (z+y) := by simp [symbol,jet_translate]

omit [DecidableEq ι] in
theorem degree_translate_le (P : MvPolynomial ι ℂ) (y : ι→ℂ) : (translate y P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  simp only [translate,aeval_monomial,algebraMap_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd ..).trans
  have last := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at last
  apply le_trans _ last
  apply Finset.sum_le_sum
  intro i _
  apply (totalDegree_pow ..).trans
  have dl : (X i+C (y i) : MvPolynomial ι ℂ).totalDegree≤1 := by
    exact (totalDegree_add _ _).trans (by simp)
  simpa using Nat.mul_le_mul_left (m i) dl

end WignerWickMultivariate
