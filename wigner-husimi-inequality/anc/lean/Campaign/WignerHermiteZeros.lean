import Campaign.WignerHermiteRadii
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Splits

/-! Simplicity and reality of all degree-n Hermite zeros. Rolle's theorem
for consecutive Gaussian derivatives produces each interior zero. The outer
pair comes from parity and the strictly growing largest positive zero. -/

noncomputable section
namespace WignerHermiteZeros

open Polynomial WignerHermiteRadii Filter Set
open scoped Topology

/-- The standard probabilists' Hermite polynomial, with real coefficients. -/
def realHermite (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

theorem eval_realHermite (n : ℕ) (x : ℝ) : (realHermite n).eval x = he n x := by
  rw [he_eq_eval, realHermite, eval_map]

theorem monic_realHermite (n : ℕ) : (realHermite n).Monic :=
  (hermite_monic n).map (Int.castRingHom ℝ)

@[simp] theorem degree_realHermite (n : ℕ) : (realHermite n).degree = n := by
  rw [realHermite, degree_map_eq_of_leadingCoeff_ne_zero _ (by simp), degree_hermite]

@[simp] theorem natDegree_realHermite (n : ℕ) : (realHermite n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_realHermite n)

theorem he_neg (n : ℕ) (x : ℝ) : he n (-x) = (-1 : ℝ)^n * he n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    rw [he_step, he_step, h₀, h₁, pow_succ (-1:ℝ) (n+1), pow_succ (-1:ℝ) n]
    ring

theorem abs_le_greatest (n : ℕ) {rho x : ℝ}
    (hg : IsGreatest {t : ℝ | he n t = 0} rho) (hx : he n x = 0) : |x| ≤ rho := by
  apply abs_le.mpr
  exact ⟨neg_le.mp (hg.2 (show he n (-x)=0 by simp [he_neg,hx])),hg.2 hx⟩

private theorem gaussian_deriv (n : ℕ) (x : ℝ) :
    deriv^[n] (fun t : ℝ => Real.exp (-(t^2/2))) x =
      (-1:ℝ)^n * he n x * Real.exp (-(x^2/2)) := by
  rw [deriv_gaussian_eq_hermite_mul_gaussian, he_eq_eval, aeval_def]
  rfl

private theorem gaussian_zero (n : ℕ) (x : ℝ) :
    deriv^[n] (fun t : ℝ => Real.exp (-(t^2/2))) x = 0 ↔ he n x = 0 := by
  rw [gaussian_deriv]
  simp [Real.exp_ne_zero]

/-- A zero of the next Hermite polynomial lies strictly between any two
real zeros of its predecessor. -/
theorem intervening_root (n : ℕ) {x y : ℝ} (hxy : x < y)
    (hx : he n x = 0) (hy : he n y = 0) :
    ∃ z ∈ Ioo x y, he (n+1) z = 0 := by
  let g := fun t : ℝ => Real.exp (-(t^2/2))
  have hc : Continuous (deriv^[n] g) := by
    have hfun : deriv^[n] g = fun t => (-1:ℝ)^n*(realHermite n).eval t*g t := by
      funext t
      rw [eval_realHermite]
      exact gaussian_deriv n t
    rw [hfun]
    dsimp [g]
    fun_prop
  obtain ⟨z,hz,hder⟩ := exists_deriv_eq_zero hxy hc.continuousOn
    (((gaussian_zero n x).2 hx).trans ((gaussian_zero n y).2 hy).symm)
  refine ⟨z,hz,(gaussian_zero (n+1) z).mp ?_⟩
  exact (Function.iterate_succ_apply' deriv n g).symm ▸ hder

private theorem after_greatest (n : ℕ) :
    ∃ r R : ℝ, IsGreatest {x : ℝ | he (n+1) x = 0} r ∧
      r < R ∧ he (n+2) R = 0 := by
  obtain ⟨r,hr,hpos⟩ := greatest_with_positive_prefix n
  have hroot : he (n+1) r = 0 := hr.1
  have hneg : he (n+2) r < 0 := by
    rw [he_step,hroot,mul_zero,zero_sub]
    exact neg_neg_of_pos (mul_pos (by positivity) (hpos n le_rfl))
  let P := realHermite (n+2)
  have hdeg : 0<P.degree := by
    change 0 < (realHermite (n+2)).degree
    rw [degree_realHermite]
    exact_mod_cast (by omega : 0 < n+2)
  have ht := P.tendsto_atTop_of_leadingCoeff_nonneg hdeg
    (show 0 ≤ P.leadingCoeff by rw [(monic_realHermite _).leadingCoeff]; norm_num)
  obtain ⟨t,hrt,htp⟩ := ((eventually_gt_atTop r).and (ht.eventually_gt_atTop 0)).exists
  obtain ⟨R,hR,hz⟩ := intermediate_value_Ioo hrt.le P.continuous.continuousOn
    (show 0 ∈ Ioo (P.eval r) (P.eval t) from ⟨by simpa [P,eval_realHermite] using hneg,htp⟩)
  exact ⟨r,R,hr,hR.1, (eval_realHermite _ _).symm.trans hz⟩

private def rootFinset (n : ℕ) := (realHermite n).roots.toFinset

private theorem root_mem {n : ℕ} {x : ℝ} : x ∈ rootFinset n ↔ he n x = 0 := by
  simp [rootFinset, mem_roots (monic_realHermite n).ne_zero, IsRoot, eval_realHermite]

private theorem card_step (n : ℕ) :
    (rootFinset (n+1)).card + 1 ≤ (rootFinset (n+2)).card := by
  obtain ⟨r,R,hr,hrR,hR⟩ := after_greatest n
  have hrpos := (abs_nonneg r).trans (abs_le_greatest _ hr hr.1)
  have hpos := hrpos.trans_lt hrR
  let A := rootFinset (n+1)
  let B := rootFinset (n+2)
  have rB : R∈B := root_mem.mpr hR
  have nrB : -R∈B := root_mem.mpr (by rw [he_neg,hR,mul_zero])
  have hmid : A.card ≤ ((B.erase R).erase (-R)).card + 1 := by
    apply Finset.card_le_of_interleaved
    intro x hx y hy hxy _
    obtain ⟨z,hz,h₀⟩ := intervening_root (n+1) hxy (root_mem.mp hx) (root_mem.mp hy)
    have hx' := (abs_le.mp (abs_le_greatest _ hr (root_mem.mp hx))).1
    have hy' := hr.2 (root_mem.mp hy)
    refine ⟨z,Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,root_mem.mpr h₀⟩⟩,hz⟩
    · exact ne_of_gt ((neg_lt_neg hrR).trans (hx'.trans_lt hz.1))
    · exact ne_of_lt (hz.2.trans (hy'.trans_lt hrR))
  have h₁ := Finset.card_erase_add_one rB
  have h₂ := Finset.card_erase_add_one (Finset.mem_erase.mpr
    ⟨(show -R ≠ R by linarith), nrB⟩ : -R ∈ B.erase R)
  change A.card+1 ≤ B.card
  omega

/-- All n zeros are real and distinct, counted as a finite set. -/
theorem card_real_roots (n : ℕ) : (realHermite n).roots.toFinset.card = n := by
  change (rootFinset n).card = n
  have hup (k : ℕ) : (rootFinset k).card ≤ k := by
    simpa only [rootFinset, natDegree_realHermite] using
      (Multiset.toFinset_card_le ((realHermite k).roots)).trans ((realHermite k).card_roots')
  apply (hup n).antisymm
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have h : 0 ∈ rootFinset 1 := root_mem.mpr (by simp)
      exact Finset.card_pos.mpr ⟨0,h⟩
    | succ n => exact (Nat.add_le_add_right ih 1).trans (card_step n)

theorem card_roots (n : ℕ) : (realHermite n).roots.card = n := by
  apply le_antisymm
  · simpa using (realHermite n).card_roots'
  · exact (card_real_roots n).ge.trans (Multiset.toFinset_card_le _)

theorem roots_nodup (n : ℕ) : (realHermite n).roots.Nodup :=
  Multiset.toFinset_card_eq_card_iff_nodup.mp ((card_real_roots n).trans (card_roots n).symm)

theorem splits_realHermite (n : ℕ) : (realHermite n).Splits :=
  splits_iff_card_roots.mpr ((card_roots n).trans (natDegree_realHermite n).symm)

#print axioms card_real_roots
#print axioms roots_nodup
#print axioms splits_realHermite
end WignerHermiteZeros
