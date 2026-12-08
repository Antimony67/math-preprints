import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The sign-radius numerical inequality for the largest Hermite roots in all
ranks at least three. Degrees 3 through 15 have explicit rational enclosures.
The large-rank estimates follow from the scalar Jacobi recurrence. We use the
probabilists' coordinate, equal to √2 times the physicists' coordinate. -/

namespace WignerHermiteRadii

open Polynomial

/-- Consecutive probabilists' Hermite values, computed by their three-term recurrence. -/
def values {K : Type*} [Ring K] (x : K) : ℕ → K × K
  | 0 => (1, x)
  | n + 1 => let (a, b) := values x n; (b, x*b - (n+1:ℕ)*a)

def he {K : Type*} [Ring K] (n : ℕ) (x : K) : K := (values x n).1

@[simp] theorem he_zero {K : Type*} [Ring K] (x : K) : he 0 x = 1 := rfl
@[simp] theorem he_one {K : Type*} [Ring K] (x : K) : he 1 x = x := rfl
theorem he_step {K : Type*} [Ring K] (n : ℕ) (x : K) :
    he (n+2) x = x*he (n+1) x - (n+1:ℕ)*he n x := rfl

private theorem derivative_step (n : ℕ) :
    derivative (hermite (n+1)) = C (n+1:ℤ) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n+1), derivative_sub, derivative_mul, derivative_X, one_mul,
      ih, derivative_mul, derivative_C, zero_mul, zero_add]
    nth_rw 1 [hermite_succ n]
    rw [hermite_succ n]
    push_cast
    simp only [map_add, map_one]
    ring

/-- The recursively evaluated function is mathlib's Hermite polynomial evaluated
in the real numbers. -/
theorem he_eq_eval (n : ℕ) (x : ℝ) :
    he n x = (hermite n).eval₂ (Int.castRingHom ℝ) x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    rw [he_step, h₀, h₁, hermite_succ (n+1), derivative_step]
    simp

private theorem he_cast (n : ℕ) (a : ℚ) : ((he n a : ℚ) : ℝ) = he n (a : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ => rw [he_step, he_step]; push_cast; rw [h₀, h₁]

/-- Positivity of all the initial Hermite polynomials at the endpoint
implies strict positivity of the last one throughout the upper ray. -/
theorem positive_above {n : ℕ} {a x : ℝ} (ha : a ≤ x)
    (hp : ∀ k ≤ n, 0 < he k a) : 0 < he n x := by
  have aux (k : ℕ) (hk : k ≤ n) :
      0 < he k x ∧ 0 ≤ he (k+1) x * he k a - he k x * he (k+1) a := by
    induction k with
    | zero => simp [ha]
    | succ k ih =>
      obtain ⟨hkx, hcross⟩ := ih (by omega)
      have hka := hp k (by omega)
      have hnext := hp (k+1) hk
      have hmul : 0 < he (k+1) x * he k a := by linarith [mul_pos hkx hnext]
      have hxnext := pos_of_mul_pos_left hmul hka.le
      refine ⟨hxnext, ?_⟩
      change 0 ≤ he (k+2) x * he (k+1) a - he (k+1) x * he (k+2) a
      rw [he_step, he_step]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg hxnext.le hnext.le),
        mul_nonneg (Nat.cast_nonneg (k+1) : (0:ℝ) ≤ (k+1:ℕ)) hcross]
  exact (aux n le_rfl).1

/-- The lower endpoint in hundredths. Each certified upper endpoint is the
next hundredth. -/
def hundredths : ℕ → ℕ
  | 3 => 173 | 4 => 233 | 5 => 285 | 6 => 332 | 7 => 375
  | 8 => 414 | 9 => 451 | 10 => 485 | 11 => 518 | 12 => 550
  | 13 => 580 | 14 => 608 | 15 => 636 | _ => 0

def lo (n : ℕ) : ℚ := (hundredths n : ℚ)/100
def hi (n : ℕ) : ℚ := (hundredths n + 1 : ℚ)/100

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem signs (n : ℕ) (hn : 3 ≤ n) (hm : n ≤ 15) :
    he n (lo n) < 0 ∧ (∀ i : Fin (n+1), 0 < he (i : ℕ) (hi n)) ∧ 0 < lo n := by
  interval_cases n <;> decide +kernel

private theorem lo_lt_hi (n : ℕ) : lo n < hi n := by unfold lo hi; linarith

private theorem he_continuous (m : ℕ) : Continuous (fun x : ℝ => he m x) := by
  simp_rw [he_eq_eval, ← Polynomial.eval_map]
  exact Polynomial.continuous _

private theorem greatest_of_root {m : ℕ} {r : ℝ} (hr : he m r = 0) :
    ∃ t, IsGreatest {x : ℝ | he m x = 0} t := by
  let p := (hermite m).map (Int.castRingHom ℝ)
  have heq (x : ℝ) : he m x = p.eval x := by rw [he_eq_eval, ← Polynomial.eval_map]
  have hp : p ≠ 0 := ((hermite_monic m).map (Int.castRingHom ℝ)).ne_zero
  have finite : Set.Finite {x : ℝ | he m x = 0} := by
    simpa only [heq, Polynomial.IsRoot] using Polynomial.finite_setOfPred_isRoot hp
  exact finite.isCompact.exists_isGreatest ⟨r, hr⟩

private theorem crossing {n : ℕ} (hn : 3 ≤ n) (hm : n ≤ 15) :
    (∃ r : ℝ, (lo n : ℝ) < r ∧ he n r = 0) ∧
      (∀ x : ℝ, (hi n : ℝ) ≤ x → 0 < he n x) := by
  obtain ⟨hl, hu, _⟩ := signs n hn hm
  have hpos (i : ℕ) (hik : i ≤ n) : 0 < he i (hi n : ℝ) := by
    rw [← he_cast]
    exact_mod_cast hu ⟨i, by omega⟩
  have hleft : he n (lo n : ℝ) < 0 := by rw [← he_cast]; exact_mod_cast hl
  have hlt : (lo n : ℝ) < (hi n : ℝ) := by exact_mod_cast lo_lt_hi n
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Ioo hlt.le (he_continuous n).continuousOn
    (show 0 ∈ Set.Ioo (he n (lo n : ℝ)) (he n (hi n : ℝ)) from ⟨hleft, hpos n le_rfl⟩)
  exact ⟨⟨r, hr.1, hroot⟩, fun _ h => positive_above h hpos⟩

/-- Each of the certified degrees has a largest real Hermite zero. -/
theorem exists_greatest {n : ℕ} (hn : 3 ≤ n) (hm : n ≤ 15) :
    ∃ r : ℝ, IsGreatest {t : ℝ | he n t = 0} r := by
  obtain ⟨⟨r, _, hz⟩, _⟩ := crossing hn hm
  exact greatest_of_root hz

/-- Interval enclosure of the genuine largest real zero. -/
theorem interval_of_greatest {n : ℕ} (hn : 3 ≤ n) (hm : n ≤ 15) {rho : ℝ}
    (hrho : IsGreatest {r : ℝ | he n r = 0} rho) :
    (lo n : ℝ) < rho ∧ rho < (hi n : ℝ) := by
  obtain ⟨⟨r, hr, hroot⟩, hpos⟩ := crossing hn hm
  refine ⟨hr.trans_le (hrho.2 (show r ∈ {r : ℝ | he n r = 0} from hroot)), ?_⟩
  by_contra! hbad
  exact (hpos rho hbad).ne' hrho.1

private theorem arithmetic (n : ℕ) (hn : 3 ≤ n) (hm : n ≤ 13) :
    0 < hi (n+2) ∧ (31:ℚ)/60 < (7/10) * lo n / hi (n+2) + 1 / hi (n+2)^2 := by
  interval_cases n <;> decide +kernel

/-- For λ = √2 ξₙ and μ = √2 ξₙ₊₂, the expression on the right is
c(ξₙ+c), with c = 1/(√2 ξₙ₊₂). -/
theorem finite_rank_radius_gap {n : ℕ} (hn : 3 ≤ n) (hm : n ≤ 13) {rho μ : ℝ}
    (hrho : IsGreatest {r : ℝ | he n r = 0} rho)
    (hμ : IsGreatest {r : ℝ | he (n+2) r = 0} μ) :
    31/60 < (1/μ) * (rho/Real.sqrt 2 + 1/μ) := by
  obtain ⟨hl, _⟩ := interval_of_greatest hn (by omega) hrho
  obtain ⟨hml, hmu⟩ := interval_of_greatest (by omega : 3 ≤ n+2) (by omega) hμ
  have hlo : 0 < (lo n : ℝ) := by exact_mod_cast (signs n hn (by omega)).2.2
  have hmlo : 0 < (lo (n+2) : ℝ) := by exact_mod_cast (signs (n+2) (by omega) (by omega)).2.2
  have hmpos := hmlo.trans hml
  have hrpos := hlo.trans hl
  have hratio : (7:ℝ)/10 ≤ 1 / Real.sqrt 2 := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
    have hs : Real.sqrt 2 ≤ 10/7 := (Real.sqrt_le_iff).mpr (by norm_num)
    linarith
  have hcert : (31:ℝ)/60 < (7/10)*(lo n : ℝ)/(hi (n+2) : ℝ) + 1/(hi (n+2) : ℝ)^2 := by
    have hc := (Rat.cast_lt (K := ℝ)).2 (arithmetic n hn hm).2
    push_cast at hc
    exact hc
  calc
    _ < _ := hcert
    _ ≤ (1 / Real.sqrt 2 * rho) / μ + 1 / μ^2 := by gcongr
    _ = _ := by ring

theorem finite_rank_radius {n : ℕ} (hn : 3 ≤ n) (hm : n ≤ 13) {rho μ : ℝ}
    (hr : IsGreatest {r : ℝ | he n r = 0} rho)
    (hμ : IsGreatest {r : ℝ | he (n+2) r = 0} μ) :
    1/2 < (1/μ) * (rho/Real.sqrt 2 + 1/μ) :=
  lt_trans (by norm_num) (finite_rank_radius_gap hn hm hr hμ)

/-- Existence and the strict radius estimate without assuming either greatest
zero in advance. -/
theorem exists_finite_rank_radius {n : ℕ} (hn : 3 ≤ n) (hm : n ≤ 13) :
    ∃ rho μ : ℝ, IsGreatest {r : ℝ | he n r = 0} rho ∧
      IsGreatest {r : ℝ | he (n+2) r = 0} μ ∧
      1/2 < (1/μ) * (rho/Real.sqrt 2 + 1/μ) := by
  obtain ⟨rho, h⟩ := exists_greatest hn (by omega)
  obtain ⟨μ, h'⟩ := exists_greatest (n := n+2) (by omega) (by omega)
  exact ⟨rho, μ, h, h', finite_rank_radius hn hm h h'⟩

/-- A root-free upper ray follows directly from the three-term recurrence. -/
theorem positive_large (m : ℕ) {x : ℝ} (hx : 0 < x) (hm : 4 * (m : ℝ) ≤ x^2) :
    0 < he (m+1) x := by
  have aux (k : ℕ) (hk : k ≤ m) :
      0 < he k x ∧ (x/2)*he k x ≤ he (k+1) x := by
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      obtain ⟨h₀,h₁⟩ := ih (by omega)
      have hk' : (k+1 : ℕ) ≤ (m : ℝ) := by exact_mod_cast hk
      have hp : 0 < he (k+1) x := lt_of_lt_of_le (mul_pos (by positivity) h₀) h₁
      refine ⟨hp, ?_⟩
      change _ ≤ he (k+2) x
      rw [he_step]
      nlinarith only [mul_nonneg (show 0 ≤ x^2-4*(k+1:ℕ) by linarith) h₀.le,
        mul_nonneg hx.le (sub_nonneg.mpr h₁)]
  obtain ⟨h₀,h₁⟩ := aux m le_rfl
  exact lt_of_lt_of_le (mul_pos (by positivity) h₀) h₁

private theorem exists_positive_above (m : ℕ) (x : ℝ) :
    ∃ y : ℝ, x < y ∧ 0 < he (m+1) y := by
  let y := max x (4*(m:ℝ)+1) + 1
  have h₁ : x < y := by dsimp [y]; linarith [le_max_left x (4*(m:ℝ)+1)]
  have h₂ : 4*(m:ℝ)+2 ≤ y := by dsimp [y]; linarith [le_max_right x (4*(m:ℝ)+1)]
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨y,h₁,positive_large _ (by linarith) ?_⟩
  nlinarith [mul_nonneg (show 0≤y-1 by linarith) (show 0≤y by linarith)]

private theorem root_after_negative {m : ℕ} {x : ℝ} (hx : he (m+1) x < 0) :
    ∃ r : ℝ, x < r ∧ he (m+1) r = 0 := by
  obtain ⟨y,hxy,hy⟩ := exists_positive_above m x
  obtain ⟨r,hr,h₀⟩ := intermediate_value_Ioo hxy.le (he_continuous (m+1)).continuousOn
    (show 0 ∈ Set.Ioo (he (m+1) x) (he (m+1) y) from ⟨hx,hy⟩)
  exact ⟨r,hr.1,h₀⟩

private theorem right_positive {m : ℕ} {r x : ℝ}
    (h : IsGreatest {x : ℝ | he (m+1) x = 0} r) (hx : r<x) : 0 < he (m+1) x := by
  rcases lt_trichotomy (he (m+1) x) 0 with hn | h₀ | hp
  · obtain ⟨y,hxy,hy⟩ := root_after_negative hn
    exact False.elim ((not_le_of_gt (hx.trans hxy)) (h.2 hy))
  · exact False.elim ((not_le_of_gt hx) (h.2 h₀))
  · exact hp

/-- At the last zero all preceding polynomials are strictly positive.
The proof obtains the last root and its strict interlacing simultaneously. -/
theorem greatest_with_positive_prefix (n : ℕ) :
    ∃ r : ℝ, IsGreatest {x : ℝ | he (n+1) x = 0} r ∧ ∀ k ≤ n, 0 < he k r := by
  induction n with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · simp [IsGreatest, upperBounds]
    · intro k hk
      have h : k=0 := by omega
      simp [h]
  | succ n ih =>
    obtain ⟨r,hr,hp⟩ := ih
    have hn : he (n+2) r < 0 := by
      have hr₀ : he (n+1) r = 0 := hr.1
      rw [he_step, hr₀, mul_zero, zero_sub]
      exact neg_neg_of_pos (mul_pos (by positivity) (hp n le_rfl))
    obtain ⟨s,hrs,hs⟩ := root_after_negative (m := n+1) hn
    obtain ⟨t,ht⟩ := greatest_of_root hs
    have hrt : r<t := hrs.trans_le (ht.2 hs)
    refine ⟨t,ht,?_⟩
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with h | h
    · subst k; exact right_positive hr hrt
    · exact positive_above hrt.le (fun i hi => hp i (by omega))

/-- The five trailing recurrence equations give the lower bound
λₙ² ≥ 3(n−4), for the largest probabilists' Hermite zero of degree n. -/
theorem lower_five (k : ℕ) {r : ℝ}
    (hr : IsGreatest {x : ℝ | he (k+6) x = 0} r) :
    Real.sqrt (3*((k:ℝ)+2)) ≤ r := by
  obtain ⟨s,hs,hpos⟩ := greatest_with_positive_prefix (k+5)
  have : s=r := hs.unique hr
  subst s
  let M : ℝ := k+2
  let a := Real.sqrt (3*M)
  let h := fun j : ℕ => he (k+j) r
  have step (j : ℕ) : r*h (j+1) = h (j+2) + ((k:ℝ)+j+1)*h j := by
    dsimp [h]
    rw [show k+(j+2)=(k+j)+2 by omega, he_step]
    push_cast
    simp only [← Nat.add_assoc]
    ring
  have hM : 0 < M := by dsimp [M]; positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha₂ : a^2=3*M := Real.sq_sqrt (by positivity)
  have hh (i : ℕ) (hi : i≤5) : 0 < h i := hpos _ (by omega)
  have h₆ : h 6 = 0 := hr.1
  let v := M^2*h 1 + M*a*h 2 + 2*M*h 3 + a*h 4 + h 5
  have hv : 0 < v := by
    dsimp [v]
    have := hh 1 (by decide); have := hh 2 (by decide); have := hh 3 (by decide)
    have := hh 4 (by decide); have := hh 5 (by decide)
    positivity
  have id : (r-a)*v = M^2*((k:ℝ)+1)*h 0 + 2*M*h 2 + 2*a*h 3 + 3*h 4 + h 6 := by
    dsimp only [v]
    have b₀ := step 0; have b₁ := step 1; have b₂ := step 2
    have b₃ := step 3; have b₄ := step 4
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,add_zero] at b₀ b₁ b₂ b₃ b₄
    dsimp only [M] at *
    linear_combination (((k:ℝ)+2)^2)*b₀ + (((k:ℝ)+2)*a)*b₁ + (2*((k:ℝ)+2))*b₂ +
       a*b₃ + b₄ - (((k:ℝ)+2)*h 2+h 4)*ha₂
  have hh₀ := hh 0 (by decide); have hh₂ := hh 2 (by decide)
  have hh₃ := hh 3 (by decide); have hh₄ := hh 4 (by decide)
  have hprod : 0 ≤ (r-a)*v := by rw [id,h₆]; positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hprod hv)

/-- All ranks at least three satisfy the strict sign-radius numerical inequality. -/
theorem all_rank_radius_gap {n : ℕ} (hn : 3 ≤ n) {rho μ : ℝ}
    (hr : IsGreatest {x : ℝ | he n x = 0} rho)
    (hμ : IsGreatest {x : ℝ | he (n+2) x = 0} μ) :
    31/60 < (1/μ) * (rho/Real.sqrt 2 + 1/μ) := by
  by_cases small : n ≤ 13
  · exact finite_rank_radius_gap hn small hr hμ
  have hn₀ : 14 ≤ n := by omega
  obtain ⟨s,hs,hpos⟩ := greatest_with_positive_prefix (n+1)
  have : s=μ := hs.unique hμ
  subst s
  have hmp : 0 < μ := by simpa using hpos 1 (by omega)
  have upper : μ^2 < 4*((n:ℝ)+1) := by
    by_contra! hexc
    have hz := positive_large (n+1) hmp (by exact_mod_cast hexc)
    exact hz.ne' hμ.1
  let k := n-6
  have hnk : k+6=n := by dsimp [k]; omega
  have hkp : 8 ≤ k := by omega
  have lower := lower_five k (r := rho) (by simpa [hnk] using hr)
  have hrp := (Real.sqrt_nonneg _).trans lower
  have lower₂ : 3*((k:ℝ)+2) ≤ rho^2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ 3*((k:ℝ)+2))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) lower _
  have hkn : (k:ℝ)+6=(n:ℝ) := by exact_mod_cast hnk
  have hks : (8:ℝ) ≤ k := by exact_mod_cast hkp
  have hs₂ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  let y : ℝ := n+1
  have hy₁ : 15 ≤ y := by dsimp [y]; exact_mod_cast (show 15 ≤ n+1 by omega)
  have hy : 0 < y := by linarith
  have hyk : y = (k:ℝ)+7 := by dsimp [y]; linarith
  change μ^2 < 4*y at upper
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have cs : ((31*y-15) * (μ*Real.sqrt 2))^2 ≤ (rho * (60*y))^2 := by
    calc
      _ = (31*y-15)^2 * μ^2 * 2 := by rw [mul_pow, mul_pow, hs₂]; ring
      _ ≤ (31*y-15)^2 * (4*y) * 2 := by gcongr
      _ ≤ (60*y)^2 * (3*((k:ℝ)+2)) := by
        have hpoly := mul_nonneg (show 0 ≤ 8*y by positivity)
          (mul_nonneg (sub_nonneg.mpr hy₁) (show 0 ≤ 389*y+15 by positivity))
        rw [show (k:ℝ)+2=y-5 by linarith]
        linarith only [show (60*y)^2*(3*(y-5))-(31*y-15)^2*(4*y)*2 =
          8*y*((y-15)*(389*y+15)) by ring, hpoly]
      _ ≤ (60*y)^2 * rho^2 := by gcongr
      _ = _ := by ring
  have major : (31*y-15)/(60*y) ≤ rho/(μ*Real.sqrt 2) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (le_of_sq_le_sq cs (by positivity))
  have gap : 1/(4*y) < 1/μ^2 := one_div_lt_one_div_of_lt (by positivity) upper
  calc
    (31:ℝ)/60 = (31*y-15)/(60*y) + 1/(4*y) := by field_simp; ring
    _ < rho/(μ*Real.sqrt 2) + 1/μ^2 := add_lt_add_of_le_of_lt major gap
    _ = _ := by ring

theorem all_rank_radius {n : ℕ} (hn : 3 ≤ n) {rho μ : ℝ}
    (hr : IsGreatest {x : ℝ | he n x = 0} rho)
    (hμ : IsGreatest {x : ℝ | he (n+2) x = 0} μ) :
    1/2 < (1/μ) * (rho/Real.sqrt 2 + 1/μ) :=
  lt_trans (by norm_num) (all_rank_radius_gap hn hr hμ)

/-- Both largest roots exist and give the uniform gap. -/
theorem exists_all_rank_radius_gap {n : ℕ} (hn : 3 ≤ n) :
    ∃ rho μ : ℝ, IsGreatest {r : ℝ | he n r = 0} rho ∧
      IsGreatest {r : ℝ | he (n+2) r = 0} μ ∧
      31/60 < (1/μ) * (rho/Real.sqrt 2 + 1/μ) := by
  have hindex : n-1+1=n := by omega
  obtain ⟨rho,hr,_⟩ := greatest_with_positive_prefix (n-1)
  rw [hindex] at hr
  obtain ⟨μ,hμ,_⟩ := greatest_with_positive_prefix (n+1)
  exact ⟨rho, μ, hr, hμ, all_rank_radius_gap hn hr hμ⟩

/-- Both greatest roots and the sign-radius estimate, for every rank at
least three, with no external assumptions. -/
theorem exists_all_rank_radius {n : ℕ} (hn : 3 ≤ n) :
    ∃ rho μ : ℝ, IsGreatest {r : ℝ | he n r = 0} rho ∧
      IsGreatest {r : ℝ | he (n+2) r = 0} μ ∧
      1/2 < (1/μ) * (rho/Real.sqrt 2 + 1/μ) := by
  have hindex : n-1+1=n := by omega
  obtain ⟨rho,hr,_⟩ := greatest_with_positive_prefix (n-1)
  rw [hindex] at hr
  obtain ⟨μ,hμ,_⟩ := greatest_with_positive_prefix (n+1)
  exact ⟨rho, μ, hr, hμ, all_rank_radius hn hr hμ⟩

/-- Rank two with the sharper Fourier slice constant 3/(4 ξ₄). As in the
large ranks, rho and μ are the probabilists' largest Hermite roots. -/
theorem rank_two_radius_gap {rho μ : ℝ}
    (hr : IsGreatest {x : ℝ | he 2 x = 0} rho)
    (hμ : IsGreatest {x : ℝ | he 4 x = 0} μ) :
    31/60 < (3*Real.sqrt 2/(4*μ))*(rho/Real.sqrt 2+3*Real.sqrt 2/(4*μ)) := by
  have hr₀ : 1 ≤ rho := hr.2 (show he 2 (1:ℝ) = 0 by norm_num [he, values])
  obtain ⟨hl,hu⟩ := interval_of_greatest (by decide : 3≤4) (by decide : 4≤15) hμ
  norm_num [lo, hi, hundredths] at hl hu
  have hmpos : 0 < μ := by linarith
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have loS : (141:ℝ)/100 ≤ Real.sqrt 2 := by
    exact (sq_le_sq₀ (by norm_num) hs0.le).mp (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hiS : Real.sqrt 2 ≤ 10/7 := Real.sqrt_le_iff.mpr (by norm_num)
  have loC : (9:ℝ)/20 ≤ 3*Real.sqrt 2/(4*μ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have loR : (7:ℝ)/10 ≤ rho/Real.sqrt 2 := by
    apply (le_div_iff₀ hs0).mpr
    linarith
  calc
    (31:ℝ)/60 < (9/20)*(7/10+9/20) := by norm_num
    _ ≤ _ := by gcongr

#print axioms he_eq_eval
#print axioms exists_finite_rank_radius
#print axioms exists_all_rank_radius
#print axioms exists_all_rank_radius_gap
#print axioms rank_two_radius_gap
end WignerHermiteRadii
