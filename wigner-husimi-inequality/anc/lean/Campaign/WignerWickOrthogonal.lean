import Campaign.GagatsosFockGaussianMoments
import Campaign.WignerWickCancellation
import Mathlib.Algebra.Polynomial.Coeff

/-! Orthogonality of the finite, two-index complex Hermite symbols under the
standard circular complex Gaussian. -/
noncomputable section
namespace WignerWickOrthogonal
open Complex Finset Polynomial MeasureTheory WignerWickCancellation GagatsosFockGaussianMoments
open scoped ComplexConjugate

private def a (m n j:ℕ) : ℂ := weight j * m.descFactorial j * n.descFactorial j
private def mono (m n:ℕ) (z:ℂ) : ℂ := z^m*(conj z)^n

private theorem expand (N m n:ℕ) (h:m≤N) (z:ℂ) :
    pair N m n z = ∑ j ∈ range (m+1),a m n j*mono (m-j) (n-j) z := by
  rw [pair_expand]
  symm
  apply sum_subset_zero_on_sdiff (range_mono (by omega))
  · intro j hj
    simp only [mem_sdiff,mem_range] at hj
    simp [Nat.descFactorial_of_lt (by omega : m<j)]
  · simp [a,mono]

private theorem mono_mul (m n k l:ℕ) (z:ℂ) : mono m n z*mono k l z=mono (m+k) (n+l) z := by simp only [mono,pow_add]; ring

theorem integrable_pair_monomial (N m n k l:ℕ) (h:m≤N) :
    Integrable (fun z:ℂ=>pair N m n z*mono l k z) gauss := by
  simp_rw [expand N m n h,sum_mul,mul_assoc,mono_mul]
  exact integrable_finsetSum _ fun j _ => (mixed_integrable (m-j+l) (n-j+k)).const_mul _

private theorem alternating (m l k:ℕ) :
    (∑j ∈ range (m+1), (-1:ℂ)^j * m.choose j * (m+l-j).choose k) =
      if m≤k then (l.choose (k-m):ℂ) else 0 := by
  let U : ℂ[X] := 1+X
  have e : (∑j ∈ range (m+1), Polynomial.C ((-1:ℂ)^j*m.choose j) * U^(m+l-j))= X^m*U^l := by
    have h := add_pow (-1:ℂ[X]) U m
    have Xeq : (-1:ℂ[X])+U=X := by dsimp [U]; ring
    rw [Xeq] at h
    rw [h,sum_mul]
    apply sum_congr rfl; intro j hj
    have e' : m+l-j=m-j+l := by have:=mem_range.mp hj; omega
    rw [e',pow_add]
    simp only [map_mul,map_pow,map_neg,map_one,map_natCast]
    ring
  have h := congrArg (fun r:ℂ[X]=>r.coeff k) e
  simpa only [finsetSum_coeff,coeff_C_mul,U,coeff_one_add_X_pow,coeff_X_pow_mul'] using h

private theorem coeff_id (m n k l j:ℕ) (hm:j≤m) (he:m+l=n+k) :
    a m n j * ((m+l-j).factorial:ℂ) =
     (n.factorial:ℂ)*k.factorial*((-1:ℂ)^j*m.choose j*(m+l-j).choose k) := by
  by_cases hn:j≤n
  · have hmk : k≤m+l-j := by omega
    have f₁ : ((m+l-j).choose k:ℂ)*k.factorial*(n-j).factorial=(m+l-j).factorial := by
      have e:= Nat.choose_mul_factorial_mul_factorial hmk
      rw [show m+l-j-k=n-j by omega] at e
      exact_mod_cast e
    have f₂ : ((n-j).factorial:ℂ)*n.descFactorial j=n.factorial := by exact_mod_cast Nat.factorial_mul_descFactorial hn
    have f₃ : (m.descFactorial j:ℂ)=j.factorial*(m.choose j:ℂ) := by exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m j
    rw [a,weight,f₃,←f₁,←f₂]
    field_simp [show (j.factorial:ℂ)≠0 by exact_mod_cast j.factorial_ne_zero]
  · simp [a,Nat.descFactorial_of_lt (by omega : n<j),Nat.choose_eq_zero_of_lt (by omega : m+l-j<k)]

private theorem pair_mono (N m n k l:ℕ) (hm:m≤N) :
    (∫z:ℂ,pair N m n z*mono l k z ∂gauss)=
      if m+l=n+k ∧ m≤k then (n.factorial:ℂ)*k.factorial*l.choose (k-m) else 0 := by
  simp_rw [expand N m n hm,sum_mul,mul_assoc,mono_mul]
  have ic (j:ℕ) : Integrable (fun z:ℂ => a m n j*mono (m-j+l) (n-j+k) z) gauss :=
    (mixed_integrable (m-j+l) (n-j+k)).const_mul _
  rw [integral_finsetSum _ (fun j _=>ic j)]
  simp_rw [integral_const_mul]
  have mon (p q:ℕ) : (∫z:ℂ,mono p q z ∂gauss)=if p=q then (p.factorial:ℂ) else 0 := mixed p q
  simp_rw [mon]
  by_cases h : m+l=n+k
  · have e (j:ℕ) (hj:j∈range (m+1)) :
        a m n j*(if m-j+l=n-j+k then ((m-j+l).factorial:ℂ) else 0) =
        ((n.factorial:ℂ)*k.factorial)*((-1:ℂ)^j*m.choose j*(m+l-j).choose k) := by
      have jm : j≤m := by have:=mem_range.mp hj; omega
      by_cases jn : j≤n
      · rw [ite_eq_left (by omega : m-j+l=n-j+k),show m-j+l=m+l-j by omega]
        exact coeff_id m n k l j jm h
      · simp [a,Nat.descFactorial_of_lt (by omega : n<j),Nat.choose_eq_zero_of_lt (by omega : m+l-j<k)]
    rw [sum_congr rfl e,←mul_sum,alternating]
    by_cases q:m≤k <;> simp [h,q,mul_assoc]
  · simp only [h,false_and,ite_false]
    apply sum_eq_zero
    intro j hj
    have jm : j≤m := by have:=mem_range.mp hj; omega
    by_cases jn : j≤n
    · rw [ite_eq_right (by omega : m-j+l≠n-j+k),mul_zero]
    · simp [a,Nat.descFactorial_of_lt (by omega : n<j)]

private theorem conj_mono (x y:ℕ) (z:ℂ) : conj (mono x y z)=mono y x z := by simp [mono,mul_comm]

private theorem kernel_expand (N m n M k l:ℕ) (hk:k≤M) (z:ℂ) :
    pair N m n z * conj (pair M k l z) =
      ∑j ∈ range (k+1), conj (a k l j) * (pair N m n z*mono (l-j) (k-j) z) := by
  conv_lhs => rw [expand M k l hk]
  simp only [map_sum,map_mul,conj_mono,mul_sum]
  apply sum_congr rfl; intro j _; ring

theorem integrable_product (N m n M k l : ℕ) (hm : m≤N) (hk : k≤M) :
    Integrable (fun z:ℂ => pair N m n z*conj (pair M k l z)) gauss := by
  simp_rw [kernel_expand N m n M k l hk]
  exact integrable_finsetSum _ fun j _ => (integrable_pair_monomial N m n (k-j) (l-j) hm).const_mul _

private theorem ordered (N m n M k l:ℕ) (hm:m≤N) (hk:k≤M) (order:k≤m) :
    (∫z:ℂ,pair N m n z*conj (pair M k l z) ∂gauss) =
      if m=k ∧ n=l then (m.factorial:ℂ)*n.factorial else 0 := by
  simp_rw [kernel_expand N m n M k l hk]
  rw [integral_finsetSum _ (fun j _ => (integrable_pair_monomial N m n (k-j) (l-j) hm).const_mul (conj (a k l j)))]
  simp_rw [integral_const_mul,pair_mono N m n _ _ hm]
  by_cases e:m=k ∧ n=l
  · obtain ⟨rfl,rfl⟩ := e
    rw [sum_eq_single 0]
    · simp [a,weight,mul_comm,add_comm]
    · intro j hj j0
      have p : ¬m≤m-j := by have := mem_range.mp hj; omega
      simp [p]
    · simp
  · rw [ite_eq_right e]
    apply sum_eq_zero
    intro j hj
    have bad : ¬(m+(l-j)=n+(k-j) ∧ m≤k-j) := by have := mem_range.mp hj; omega
    simp [bad]

/-- Orthogonality of the actual two-index complex Hermite polynomials. Different
valid degree cutoffs are allowed on the two factors. -/
theorem orthogonal_general (N m n M k l : ℕ) (hm:m≤N) (hk:k≤M) :
    (∫z:ℂ,pair N m n z*conj (pair M k l z) ∂gauss) =
      if m=k ∧ n=l then (m.factorial:ℂ)*n.factorial else 0 := by
  by_cases order:k≤m
  · exact ordered N m n M k l hm hk order
  · have rev := ordered M k l N m n hk hm (by omega)
    rw [ite_eq_right (by omega : ¬(k=m ∧ l=n))] at rev
    rw [ite_eq_right (by omega : ¬(m=k ∧ n=l))]
    have h := congrArg (starRingEnd ℂ) rev
    rw [map_zero,←integral_conj] at h
    simpa only [map_mul,Complex.conj_conj,mul_comm] using h

theorem orthogonal (N m n k l : ℕ) (hm:m≤N) (hk:k≤N) :
    (∫z:ℂ,pair N m n z*conj (pair N k l z) ∂gauss) =
      if m=k ∧ n=l then (m.factorial:ℂ)*n.factorial else 0 :=
  orthogonal_general N m n N k l hm hk

end WignerWickOrthogonal
