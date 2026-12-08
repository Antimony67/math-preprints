import Campaign.WignerHermiteZeros
import Campaign.WignerSlicePolynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Gaussian integration of polynomials and positive Gauss–Hermite quadrature. -/
noncomputable section

open Polynomial MeasureTheory
open scoped BigOperators Polynomial

namespace WignerGaussianMoment

def weight (x : ℝ) := Real.exp (-(x^2/2))

def H (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

theorem H_monic (n : ℕ) : (H n).Monic := (hermite_monic n).map _

@[simp] theorem H_natDegree (n : ℕ) : (H n).natDegree = n := by
  simpa [H] using (hermite_monic n).natDegree_map (Int.castRingHom ℝ)

theorem integrable_weight (P : ℝ[X]) : Integrable fun x : ℝ => P.eval x * weight x := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    convert hp.add hq using 1
    ext x
    simp [add_mul]
  | monomial n c =>
    have hh := integrable_rpow_mul_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)
      (s := (n : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    convert hh.const_mul c using 1
    ext x
    rw [Real.rpow_natCast, eval_monomial]
    simp only [weight]
    rw [show -(x^2 / 2) = -(1/2 : ℝ) * x^2 by ring]
    ring

def gauss (P : ℝ[X]) : ℝ := ∫ x : ℝ, P.eval x * weight x

@[simp] theorem gauss_add (P Q : ℝ[X]) : gauss (P+Q) = gauss P + gauss Q := by
  simp only [gauss, eval_add, add_mul]
  exact integral_add (integrable_weight P) (integrable_weight Q)

@[simp] theorem gauss_C_mul (a : ℝ) (P : ℝ[X]) : gauss (C a * P) = a * gauss P := by
  simp only [gauss, eval_mul, eval_C, mul_assoc, integral_const_mul]

@[simp] theorem gauss_zero : gauss 0 = 0 := by simp [gauss]

theorem raising_adjoint (P Q : ℝ[X]) :
    gauss ((X*P-P.derivative)*Q) = gauss (P*Q.derivative) := by
  have gd (x : ℝ) : HasDerivAt weight ((-x) * weight x) x := by
    have he : HasDerivAt (fun y : ℝ => -(y^2/2)) (-x) x := by
      convert (((hasDerivAt_id x).pow 2).div_const 2).neg using 1
      · rfl
      · simp
    change HasDerivAt (fun y : ℝ => Real.exp (-(y^2/2))) _ x
    simpa [weight, mul_comm] using he.exp
  let A (x : ℝ) := P.eval x * weight x
  let A' (x : ℝ) := (P.derivative - X*P).eval x * weight x
  have da (x : ℝ) : HasDerivAt A (A' x) x := by
    convert (P.hasDerivAt x).mul (gd x) using 1
    simp [A']
    ring
  have hInt (T : ℝ[X]) (U : ℝ[X]) :
      Integrable (fun x : ℝ => T.eval x * weight x * U.eval x) := by
    convert integrable_weight (T*U) using 1
    ext x
    simp only [eval_mul]
    ring
  have ib := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := A) (u' := A') (v := fun x => Q.eval x) (v' := fun x => Q.derivative.eval x)
    (fun x _ => da x) (fun x _ => Q.hasDerivAt x)
    (hInt P Q.derivative) (hInt (P.derivative-X*P) Q) (hInt P Q)
  calc
    gauss ((X*P-P.derivative)*Q) = -(∫ x : ℝ, A' x * Q.eval x) := by
      rw [← integral_neg]
      unfold gauss
      congr 1
      ext x
      simp only [A', eval_mul, eval_sub, eval_X]
      ring
    _ = _ := by
      rw [← ib]
      unfold gauss
      congr 1
      ext x
      simp only [A, eval_mul]
      ring

theorem gauss_H_orthogonal (n : ℕ) (Q : ℝ[X]) (hq : Q.degree < n) :
    gauss (H n * Q) = 0 := by
  induction n generalizing Q with
  | zero =>
    have : Q = 0 := by
      by_contra hn
      rw [Polynomial.degree_eq_natDegree hn] at hq
      exact_mod_cast (Nat.not_lt_zero _ (by exact_mod_cast hq))
    simp [this]
  | succ n ih =>
    have hs : H (n+1) = X * H n - (H n).derivative := by
      simp [H, Polynomial.derivative_map]
    rw [hs, raising_adjoint]
    apply ih
    by_cases h : Q = 0
    · simp [h]
    · have := Polynomial.degree_derivative_lt h
      have hd := Polynomial.degree_eq_natDegree h
      by_cases h' : Q.derivative = 0
      · simp [h']
      · rw [Polynomial.degree_eq_natDegree h'] at this ⊢
        rw [hd] at hq this
        exact_mod_cast (by
          have h₁ : Q.derivative.natDegree < Q.natDegree := by exact_mod_cast this
          have h₂ : Q.natDegree < n+1 := by exact_mod_cast hq
          omega : Q.derivative.natDegree < n)

@[simp] theorem gauss_sum {ι : Type*} (s : Finset ι) (P : ι → ℝ[X]) :
    gauss (∑ i ∈ s, P i) = ∑ i ∈ s, gauss (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

/-- Exactness through degree 2n−1. The node set consists of the real Hermite zeros. -/
theorem quadrature_of_nodes {n : ℕ} (hn : 0 < n) (s : Finset ℝ)
    (hc : s.card = n) (hz : ∀ x ∈ s, (H n).eval x = 0)
    (P : ℝ[X]) (hp : P.natDegree < 2*n) :
    gauss P = ∑ x ∈ s, P.eval x * gauss (Lagrange.basis s id x) := by
  classical
  have hdH : (H n).degree = n :=
    (degree_eq_natDegree (H_monic n).ne_zero).trans (by simp)
  have hrem : (P %ₘ H n).degree < s.card := by
    rw [hc, ← hdH]
    exact degree_modByMonic_lt P (H_monic n)
  have hquot : (P /ₘ H n).degree < n := by
    by_cases h : P /ₘ H n = 0
    · simp [h]
    rw [degree_eq_natDegree h, natDegree_divByMonic P (H_monic n), H_natDegree]
    exact_mod_cast (by omega : P.natDegree - n < n)
  have decomp := modByMonic_add_div P (H n)
  have heval (x : ℝ) (hx : x ∈ s) : (P %ₘ H n).eval x = P.eval x := by
    have this := congrArg (eval x) decomp
    simpa [hz x hx] using this
  calc
    gauss P = gauss (P %ₘ H n) := by
      have := congrArg gauss decomp
      simpa [gauss_H_orthogonal n _ hquot] using this.symm
    _ = gauss (Lagrange.interpolate s id (fun x => P.eval x)) := by
      congr 1
      exact Lagrange.eq_interpolate_of_eval_eq _ Function.injective_id.injOn hrem heval
    _ = _ := by simp [Lagrange.interpolate_apply]

theorem quadrature_weights_nonneg {n : ℕ} (hn : 0 < n) (s : Finset ℝ)
    (hc : s.card = n) (hz : ∀ x ∈ s, (H n).eval x = 0) {i : ℝ} (hi : i ∈ s) :
    0 ≤ gauss (Lagrange.basis s id i) := by
  classical
  let B := Lagrange.basis s id i
  have hb : B.natDegree = n-1 := by
    simpa [B, hc] using Lagrange.natDegree_basis (v := id) Function.injective_id.injOn hi
  have hsq : (B^2).natDegree < 2*n := by
    rw [natDegree_pow, hb]
    omega
  have heq := quadrature_of_nodes hn s hc hz (B^2) hsq
  have hw : gauss (B^2) = gauss B := by
    rw [heq, Finset.sum_eq_single i]
    · have hh : (Lagrange.basis s id i).eval i = 1 :=
        Lagrange.eval_basis_self Function.injective_id.injOn hi
      simp [B, hh]
    · intro j hj hji
      have hh : (Lagrange.basis s id i).eval j = 0 :=
        Lagrange.eval_basis_of_ne (v := id) hji.symm hj
      simp [B, hh]
    · simp [hi]
  rw [← show gauss (Lagrange.basis s id i) = gauss B from rfl, ← hw]
  exact integral_nonneg fun x => by
    simp [eval_pow, weight]
    positivity

theorem standard_moment_of_nodes {N : ℕ} (s : Finset ℝ)
    (hc : s.card = N+2) (hz : ∀ x ∈ s, (H (N+2)).eval x = 0)
    (r : ℝ) (hr : ∀ x ∈ s, x^2 ≤ r^2)
    (V : ℝ[X]) (hv : V.natDegree ≤ 2*N) (hvpos : ∀ x : ℝ, 0 ≤ V.eval x) :
    gauss (X^2*V) ≤ r^2 * gauss V := by
  have h1 := quadrature_of_nodes (n := N+2) (by omega) s hc hz V (by omega)
  have hd : ((X:ℝ[X])^2*V).natDegree < 2*(N+2) := by
    have hh : ((X:ℝ[X])^2*V).natDegree ≤ ((X:ℝ[X])^2).natDegree + V.natDegree :=
      natDegree_mul_le
    simp only [natDegree_pow, natDegree_X, mul_one] at hh
    omega
  rw [quadrature_of_nodes (n := N+2) (by omega) s hc hz _ hd, h1, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  simp only [eval_mul, eval_pow, eval_X]
  have hwt := quadrature_weights_nonneg (n := N+2) (by omega) s hc hz hx
  exact (mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_right (hr x hx) (mul_nonneg (hvpos x) hwt))

/-- The Gaussian moment inequality in probabilists' Hermite coordinates. -/
theorem standard_second_moment (N : ℕ) (μ : ℝ)
    (hg : IsGreatest {x : ℝ | WignerHermiteRadii.he (N+2) x = 0} μ)
    (V : ℝ[X]) (hv : V.natDegree ≤ 2*N) (hp : ∀ x, 0 ≤ V.eval x) :
    gauss (X^2*V) ≤ μ^2 * gauss V := by
  classical
  let s := (H (N+2)).roots.toFinset
  have sz : s.card = N+2 := WignerHermiteZeros.card_real_roots _
  have zero (x : ℝ) (hx : x ∈ s) : (H (N+2)).eval x = 0 :=
    (Polynomial.mem_roots (H_monic _).ne_zero).mp (Multiset.mem_toFinset.mp hx)
  apply standard_moment_of_nodes s sz zero μ _ V hv hp
  intro x hx
  have hz : WignerHermiteRadii.he (N+2) x = 0 := by
    rw [← WignerHermiteZeros.eval_realHermite]
    exact zero x hx
  have h := WignerHermiteZeros.abs_le_greatest _ hg hz
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2

theorem rescale (P : ℝ[X]) :
    gauss P = Real.sqrt 2 * ∫ q : ℝ, P.eval (Real.sqrt 2*q) * Real.exp (-(q^2)) := by
  have h := Measure.integral_comp_mul_left (fun x : ℝ => P.eval x * weight x) (Real.sqrt 2)
  have hs : 0 < Real.sqrt 2 := by positivity
  simp only [abs_of_pos (inv_pos.mpr hs), smul_eq_mul] at h
  have hw (q : ℝ) : weight (Real.sqrt 2 * q) = Real.exp (-(q^2)) := by
    simp [weight, mul_pow]
  simp_rw [hw] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  rfl

/-- For every nonnegative degree ≤ 2N polynomial, the second moment with
weight exp(−q²) is bounded by the mass times the largest physicists' Hermite
zero squared. The parameter μ is its probabilists' value, √2 times larger. -/
theorem physicists_second_moment (N : ℕ) (μ : ℝ)
    (hg : IsGreatest {x : ℝ | WignerHermiteRadii.he (N+2) x = 0} μ)
    (V : ℝ[X]) (hv : V.natDegree ≤ 2*N) (hp : ∀ x, 0 ≤ V.eval x) :
    (∫ q : ℝ, q^2 * (V.eval q * Real.exp (-(q^2)))) ≤
      (μ/Real.sqrt 2)^2 * ∫ q : ℝ, V.eval q * Real.exp (-(q^2)) := by
  let c := Real.sqrt 2
  have hc : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc2 : c^2 = 2 := Real.sq_sqrt (by norm_num)
  let U := V.comp (C c⁻¹ * X)
  have hu : U.natDegree ≤ 2*N := by
    simpa [U, natDegree_comp, hc.ne'] using hv
  have hup (x : ℝ) : 0 ≤ U.eval x := by simpa [U] using hp (c⁻¹*x)
  have he (q : ℝ) : U.eval (c*q) = V.eval q := by
    simp [U, hc.ne']
  have h := standard_second_moment N μ hg U hu hup
  rw [rescale, rescale] at h
  change c * (∫ q : ℝ, (X^2*U).eval (c*q) * Real.exp (-(q^2))) ≤
    μ^2 * (c * ∫ q : ℝ, U.eval (c*q) * Real.exp (-(q^2))) at h
  simp_rw [eval_mul, eval_pow, eval_X, he, mul_pow, hc2] at h
  have hi : (∫ q : ℝ, 2*q^2*V.eval q*Real.exp (-(q^2))) =
      2*∫ q : ℝ, q^2*(V.eval q*Real.exp (-(q^2))) := by
    simp_rw [mul_assoc]
    rw [integral_const_mul]
  rw [hi] at h
  change _ ≤ (μ/c)^2 * _
  rw [div_pow, hc2]
  have hh : (2*∫ q : ℝ, q^2*(V.eval q*Real.exp (-(q^2)))) ≤
      μ^2 * ∫ q : ℝ, V.eval q*Real.exp (-(q^2)) := by
    apply (le_of_mul_le_mul_left _ hc)
    simpa [mul_left_comm, mul_assoc] using h
  linarith

/-- The actual normalized Fourier-zero measure, with its translated polynomial
density, satisfies the same bound with no assumptions on a normalization constant. -/
theorem slice_second_moment (N : ℕ) (μ : ℝ)
    (hg : IsGreatest {x : ℝ | WignerHermiteRadii.he (N+2) x = 0} μ)
    (V : ℝ[X]) (hv : V.natDegree ≤ 2*N) (hp : ∀ x, 0 ≤ V.eval x)
    (hn : V ≠ 0) (v : ℝ) :
    Integrable (fun q : ℝ => q^2) (WignerSlicePolynomial.sliceMeasure V v) ∧
      (∫ q : ℝ, q^2 ∂WignerSlicePolynomial.sliceMeasure V v) ≤ (μ/Real.sqrt 2)^2 := by
  let U := V.comp (X-C v)
  let d := WignerSlicePolynomial.density V v
  let m : ℝ := ∫ q, d q
  have hm : 0 < m := WignerSlicePolynomial.density_mass_pos V v hp hn
  have hd (q : ℝ) : d q = U.eval q * Real.exp (-(q^2)) := by
    simp [d, U, WignerSlicePolynomial.density, mul_comm]
  have dn (q : ℝ) : 0 ≤ d q := by
    exact mul_nonneg (Real.exp_pos _).le (hp (q-v))
  have hu : U.natDegree ≤ 2*N := by simpa [U, natDegree_comp] using hv
  have hup (q : ℝ) : 0 ≤ U.eval q := by simpa [U] using hp (q-v)
  have da : Measurable (fun q => ENNReal.ofReal (d q/m)) :=
    ((WignerSlicePolynomial.continuous_density V v).div_const m).measurable.ennreal_ofReal
  have near : ∀ᵐ q : ℝ, ENNReal.ofReal (d q/m) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have cancel (q : ℝ) : (ENNReal.ofReal (d q/m)).toReal = d q/m :=
    ENNReal.toReal_ofReal (div_nonneg (dn q) hm.le)
  have hi : Integrable (fun q : ℝ => q^2*d q) := by
    have e := WignerSlicePolynomial.integrable_gaussian_eval (X^2*U)
    apply e.congr
    filter_upwards with q
    rw [hd]
    simp only [eval_mul, eval_pow, eval_X]
    ring
  change Integrable _ (volume.withDensity fun q => ENNReal.ofReal (d q/m)) ∧
    (∫ q : ℝ, q^2 ∂volume.withDensity (fun q => ENNReal.ofReal (d q/m))) ≤ _
  constructor
  · rw [integrable_withDensity_iff da near]
    simpa only [cancel, ← mul_div_assoc] using hi.div_const m
  · rw [integral_withDensity_eq_integral_toReal_smul da near]
    simp_rw [cancel, smul_eq_mul, div_mul_eq_mul_div, mul_comm (d _)]
    rw [integral_div]
    apply (div_le_iff₀ hm).mpr
    have hb := physicists_second_moment N μ hg U hu hup
    simpa only [← hd] using hb

end WignerGaussianMoment
