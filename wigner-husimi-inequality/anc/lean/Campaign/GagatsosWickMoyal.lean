import Campaign.GagatsosFockEnergy
import Campaign.WignerWickTranslation

/-! Complex Hermite orthogonality tensorizes to the exact Moyal isometry
for finite polarized Wick symbols. -/
noncomputable section
namespace GagatsosWickMoyal
open Complex MeasureTheory Finset WignerWickCancellation WignerWickMultivariate GagatsosFockEnergy
open scoped ComplexConjugate

/-- The one-mode orthogonality used in this tensorization. -/
def OneMode (N : ℕ) : Prop := ∀ m n k l : ℕ, m≤N → n≤N → k≤N → l≤N →
  Integrable (fun z : ℂ => pair N m n z * conj (pair N k l z)) GagatsosFockGaussianMoments.gauss ∧
  (∫ z : ℂ, pair N m n z*conj (pair N k l z) ∂GagatsosFockGaussianMoments.gauss) =
    if m=k ∧ n=l then ((m.factorial*n.factorial:ℕ):ℂ) else 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tensor_moyal_of_orthogonal (N : ℕ) (ho : OneMode N) (P Q : MvPolynomial ι ℂ)
    (hp : P.totalDegree≤N) (hq : Q.totalDegree≤N) :
    Integrable (fun z => ‖symbol N P Q z‖^2) (law ι) ∧
     (∫ z, ‖symbol N P Q z‖^2 ∂law ι) = energy P 1 * energy Q 1 := by
  classical
  let J := (ι→₀ℕ) × (ι→₀ℕ)
  let S : Finset J := P.support ×ˢ Q.support
  let C := fun j:J => P.coeff j.1 * conj (Q.coeff j.2)
  let H := fun (j : J) (z : ι→ℂ) => ∏ i, pair N (j.1 i) (j.2 i) (z i)
  let fct := fun m : ι→₀ℕ => ∏ i, ((m i).factorial:ℝ)
  let W := fun j : J => fct j.1*fct j.2
  have lim {T : MvPolynomial ι ℂ} {m : ι→₀ℕ} (ht : T.totalDegree≤N) (h : m∈T.support) (i : ι) : m i≤N :=
    ((MvPolynomial.le_degreeOf_of_mem_support i h).trans (T.degreeOf_le_totalDegree i)).trans ht
  have e (x : ι→ℂ) : symbol N P Q x=∑ j∈S,C j * H j x := by
    rw [symbol_expand,Finset.sum_product]
  have gram (u v : J) (hu : u∈S) (hv : v∈S) := fun i => ho (u.1 i) (u.2 i) (v.1 i) (v.2 i)
    (lim hp (Finset.mem_product.mp hu).1 i) (lim hq (Finset.mem_product.mp hu).2 i)
    (lim hp (Finset.mem_product.mp hv).1 i) (lim hq (Finset.mem_product.mp hv).2 i)
  have form (u v : J) (z : ι→ℂ) : H u z*conj (H v z) =
      ∏ i, pair N (u.1 i) (u.2 i) (z i)*conj (pair N (v.1 i) (v.2 i) (z i)) := by
    simp only [H,map_prod,Finset.prod_mul_distrib]
  have hi (u : J) (uS : u∈S) (v : J) (vS : v∈S) : Integrable (fun z => H u z*conj (H v z)) (law ι) := by
    simp_rw [form]
    exact Integrable.fintype_prod fun i => (gram u v uS vS i).1
  have he (u : J) (uS : u∈S) (v : J) (vS : v∈S) : (∫z,H u z*conj (H v z) ∂law ι)=
      if u=v then (W u:ℂ) else 0 := by
    simp_rw [form]
    rw [integral_fintype_prod_eq_prod (μ:= fun _ : ι => GagatsosFockGaussianMoments.gauss)
      (fun i (z:ℂ) => pair N (u.1 i) (u.2 i) z*conj (pair N (v.1 i) (v.2 i) z))]
    simp_rw [(gram u v uS vS _).2]
    by_cases eq : u=v
    · subst v
      simp [W,fct,Finset.prod_mul_distrib]
    · obtain ⟨i,h⟩ : ∃ i, ¬(u.1 i = v.1 i ∧ u.2 i = v.2 i) := by
        by_contra! h
        exact eq (Prod.ext (Finsupp.ext fun j => (h j).1) (Finsupp.ext fun j => (h j).2))
      rw [ite_eq_right eq,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])]
  simp_rw [e]
  obtain ⟨hint,hintEq⟩ := finite_parseval (law ι) S H C W hi he
  refine ⟨hint,hintEq.trans ?_⟩
  simp only [S,C,W,fct,energy,one_pow,one_mul,Finset.sum_mul,Finset.mul_sum,norm_mul,Complex.norm_conj,mul_pow]
  rw [Finset.sum_product P.support Q.support (fun (u : J) => (‖P.coeff u.1‖^2*‖Q.coeff u.2‖^2)*((∏ i,((u.1 i).factorial:ℝ))*(∏ i,((u.2 i).factorial:ℝ)))),Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m _
  apply Finset.sum_congr rfl; intro n _; ring

end GagatsosWickMoyal
