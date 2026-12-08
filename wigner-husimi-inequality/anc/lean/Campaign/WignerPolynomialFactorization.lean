module

public import Campaign.WignerSlicePolynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section
open MeasureTheory ProbabilityTheory Complex Set
open scoped Polynomial FourierTransform ComplexOrder

namespace WignerSlicePolynomial

/-- Hermite moment multiplier for the Laplace transform of the Gaussian of
variance one half. -/
noncomputable def momentPolynomial : ℕ → ℂ[X]
  | 0 => 1
  | n+1 => (momentPolynomial n).derivative + Polynomial.C (1/2) * Polynomial.X * momentPolynomial n

private noncomputable abbrev γ := gaussianReal 0 (1/2)
private noncomputable def monomialMoment (n : ℕ) (z : ℂ) : ℂ :=
  ∫ p : ℝ, (p:ℂ)^n * Complex.exp (z*p) ∂γ

private lemma monomialMoment_eq (n : ℕ) (z : ℂ) :
    monomialMoment n z = (momentPolynomial n).eval z * Complex.exp (z^2/4) := by
  induction n generalizing z with
  | zero =>
    have h := complexMGF_id_gaussianReal (μ := 0) (v := (1/2:NNReal)) z
    simp only [complexMGF, id_eq] at h
    simp only [monomialMoment, momentPolynomial, pow_zero, one_mul, Polynomial.eval_one]
    rw [h]
    congr 1
    push_cast
    ring
  | succ n ih =>
    have hz : z.re ∈ interior (integrableExpSet id γ) := by simp [integrableExpSet_id_gaussianReal]
    have hd : HasDerivAt (monomialMoment n) (monomialMoment (n+1) z) z :=
      hasDerivAt_integral_pow_mul_exp hz n
    rw [show monomialMoment n = _ from funext ih] at hd
    have he : HasDerivAt (fun z : ℂ => Complex.exp (z^2/4))
        (Complex.exp (z^2/4) * (z/2)) z := by
      convert (((hasDerivAt_id z).pow 2).div_const 4).cexp using 1 <;> simp
      ring
    have hd' := ((momentPolynomial n).hasDerivAt z).mul he
    rw [hd.unique hd']
    simp [momentPolynomial, add_mul]
    ring

private lemma momentPolynomial_degree (n : ℕ) : (momentPolynomial n).natDegree ≤ n := by
  induction n with
  | zero => simp [momentPolynomial]
  | succ n ih =>
    rw [momentPolynomial]
    apply Polynomial.natDegree_add_le_of_degree_le
    · exact (Polynomial.natDegree_derivative_le _).trans (by omega)
    · exact (Polynomial.natDegree_mul_le ..).trans <| by
        calc
          _ ≤ (Polynomial.C (1/2:ℂ) * Polynomial.X).natDegree + n := by omega
          _ ≤ _ := by simp [Nat.add_comm]

/-- Gaussian-moment transform of a polynomial before rotation into the
Fourier frequency coordinate. -/
noncomputable def momentTransform (B : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (B.natDegree+1), Polynomial.C (B.coeff i) * momentPolynomial i

private lemma momentTransform_degree (B : ℂ[X]) : (momentTransform B).natDegree ≤ B.natDegree := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_C_mul_le ..).trans ((momentPolynomial_degree i).trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem momentTransform_eval (B : ℂ[X]) (z : ℂ) :
    (∫ q : ℝ, B.eval (q:ℂ) * Complex.exp (z*q) ∂gaussianReal 0 (1/2)) =
    (momentTransform B).eval z * Complex.exp (z^2/4) := by
  have hm (i : ℕ) : Integrable (fun q : ℝ =>
      B.coeff i * ((q:ℂ)^i * Complex.exp (z*q))) γ := by
    apply Integrable.const_mul
    exact integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
      (X := id) (by simp [integrableExpSet_id_gaussianReal]) i
  calc
    _ = ∫ q : ℝ, ∑ i ∈ Finset.range (B.natDegree+1),
          B.coeff i * ((q:ℂ)^i * Complex.exp (z*q)) ∂γ := by
      apply integral_congr_ae
      filter_upwards with q
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      simp only [mul_assoc]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hm i)]
      simp_rw [integral_const_mul]
      change (∑ i ∈ Finset.range _, B.coeff i * monomialMoment i z) = _
      simp_rw [monomialMoment_eq]
      simp [momentTransform, Polynomial.eval_finsetSum, Finset.sum_mul, mul_assoc]

/-- The complex polynomial multiplying the real Gaussian in the lag
variable of a wavefunction slice. -/
noncomputable def lagPolynomial (P : ℂ[X]) (x : ℝ) : ℂ[X] :=
  P.comp (Polynomial.C (x:ℂ) + Polynomial.X) *
    (P.map (starRingEnd ℂ)).comp (Polynomial.C (x:ℂ) - Polynomial.X)

private lemma lagPolynomial_eval (P : ℂ[X]) (x t : ℝ) :
    (lagPolynomial P x).eval (t:ℂ) =
    P.eval ((x+t:ℝ):ℂ) * star (P.eval ((x-t:ℝ):ℂ)) := by
  have hmap := Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) (((x-t : ℝ) : ℂ))
  have hh : (P.map (starRingEnd ℂ)).eval ((x:ℂ)-t) = star (P.eval ((x:ℂ)-t)) := by simpa using hmap
  simp only [lagPolynomial, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Complex.ofReal_add, Complex.ofReal_sub,
    hh]

private lemma lagPolynomial_degree (P : ℂ[X]) (x : ℝ) :
    (lagPolynomial P x).natDegree ≤ 2*P.natDegree := by
  have h₁ : (P.comp (Polynomial.C (x:ℂ)+Polynomial.X)).natDegree ≤ P.natDegree :=
    Polynomial.natDegree_comp_le.trans (by simp)
  have hd : (Polynomial.C (x:ℂ) - Polynomial.X).natDegree ≤ 1 :=
    Polynomial.natDegree_sub_le _ _ |>.trans (by simp)
  have h₂ : ((P.map (starRingEnd ℂ)).comp (Polynomial.C (x:ℂ) - Polynomial.X)).natDegree ≤
      P.natDegree :=
    Polynomial.natDegree_comp_le.trans (by grw [hd, Polynomial.natDegree_map_le]; simp)
  exact (Polynomial.natDegree_mul_le ..).trans (by omega)

/-- The degree-bounded complex Fourier polynomial. -/
noncomputable def complexFactor (P : ℂ[X]) (x : ℝ) : ℂ[X] :=
  (momentTransform (lagPolynomial P x)).comp (Polynomial.C (-2*I) * Polynomial.X)

private lemma complexFactor_degree (P : ℂ[X]) (x : ℝ) :
    (complexFactor P x).natDegree ≤ 2*P.natDegree :=
  Polynomial.natDegree_comp_le.trans (by
    grw [momentTransform_degree, lagPolynomial_degree, Polynomial.natDegree_C_mul_le]
    simp)

theorem fourier_eq_complexFactor (P : ℂ[X]) (x p : ℝ) :
    𝓕 (lagKernel P x) (p/Real.pi) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (-(p:ℂ)^2) * (complexFactor P x).eval (p:ℂ) := by
  let z := -2*I*(p:ℂ)
  have hz : z^2 / 4 = -(p:ℂ)^2 := by dsimp [z]; ring_nf; simp
  have h := momentTransform_eval (lagPolynomial P x) z
  rw [gaussian_convert] at h
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hf : 𝓕 (lagKernel P x) (p/Real.pi) =
      ∫ t : ℝ, Complex.exp (-(t:ℂ)^2) * ((lagPolynomial P x).eval (t:ℂ) *
        Complex.exp (z*t)) := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with t
    rw [lagPolynomial_eval, lagKernel]
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Complex.ofReal_div, smul_eq_mul, z]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have he : -(2:ℂ) * Real.pi * (p/Real.pi * t : ℂ) * I = -2*I*p*t := by
      field_simp
    rw [he]
    ring
  rw [hz] at h
  rw [hf]
  simp only [complexFactor, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  change _ = (Real.sqrt Real.pi : ℂ) * Complex.exp (-(p:ℂ)^2) *
    (momentTransform (lagPolynomial P x)).eval z
  calc
    _ = (Real.sqrt Real.pi : ℂ) * ((Real.sqrt Real.pi : ℂ)⁻¹ * _) := by
      rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
    _ = _ := by rw [h]; ring

private lemma lagKernel_neg (P : ℂ[X]) (x t : ℝ) :
    lagKernel P x (-t) = star (lagKernel P x t) := by
  simp [lagKernel, ← Complex.exp_conj, sub_eq_add_neg, mul_comm]

/-- Reflection of the real lag is complex conjugation, so the physical
Fourier slice takes real values for any complex state polynomial. -/
theorem fourier_lagKernel_im_zero (P : ℂ[X]) (x p : ℝ) :
    (𝓕 (lagKernel P x) (p/Real.pi)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [Real.fourier_eq', ← integral_conj]
  rw [← integral_neg_eq_self (fun t : ℝ =>
    Complex.exp ((↑(-2*Real.pi*inner ℝ t (p/Real.pi)) : ℂ)*I) • lagKernel P x t)]
  apply integral_congr_ae
  filter_upwards with t
  rw [lagKernel_neg]
  simp [smul_eq_mul, ← Complex.exp_conj, RCLike.inner_apply]
  left
  congr 1
  norm_num
  left
  exact map_ofNat (starRingEnd ℂ) 2

private noncomputable def coeffRe (Q : ℂ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (Q.natDegree+1), Polynomial.monomial i (Q.coeff i).re

private lemma coeffRe_eval (Q : ℂ[X]) (p : ℝ) : (coeffRe Q).eval p = (Q.eval (p:ℂ)).re := by
  rw [Polynomial.eval_eq_sum_range (p:ℂ)]
  simp [coeffRe, Polynomial.eval_finsetSum, Complex.re_sum, ← Complex.ofReal_pow, Complex.mul_re]

private lemma coeffRe_degree (Q : ℂ[X]) : (coeffRe Q).natDegree ≤ Q.natDegree := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_monomial_le ..).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

/-- Real polynomial multiplying `√π exp(-p²)` in the physical Fourier slice. -/
noncomputable def sliceFactor (P : ℂ[X]) (x : ℝ) : ℝ[X] :=
  coeffRe (complexFactor P x)

theorem sliceFactor_degree (P : ℂ[X]) (x : ℝ) :
    (sliceFactor P x).natDegree ≤ 2*P.natDegree :=
  (coeffRe_degree _).trans (complexFactor_degree P x)

theorem wigner_factorization (P : ℂ[X]) (x p : ℝ) :
    𝓕 (lagKernel P x) (p/Real.pi) = (Real.sqrt Real.pi : ℂ) *
      ((density (sliceFactor P x) 0 p : ℝ) : ℂ) := by
  have h := congrArg Complex.re (fourier_eq_complexFactor P x p)
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp] at h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
    Complex.mul_im, add_zero] at h
  apply Complex.ext
  · change _ = ((Real.sqrt Real.pi : ℂ) * (((Real.exp (-p^2) *
      (sliceFactor P x).eval (p-0)) : ℝ) : ℂ)).re
    rw [← Complex.ofReal_mul, Complex.ofReal_re, sub_zero]
    simpa only [sliceFactor, coeffRe_eval, mul_assoc] using h
  · simp [fourier_lagKernel_im_zero]

theorem sliceFactor_nonnegative (P : ℂ[X]) (x : ℝ)
    (hn : ∀ p : ℝ, 0 ≤ (𝓕 (lagKernel P x) (p / Real.pi)).re) (p : ℝ) :
    0 ≤ (sliceFactor P x).eval p := by
  have h := hn p
  rw [wigner_factorization] at h
  change 0 ≤ ((Real.sqrt Real.pi : ℂ) *
    (((Real.exp (-p^2) * (sliceFactor P x).eval (p-0)) : ℝ) : ℂ)).re at h
  rw [← Complex.ofReal_mul, Complex.ofReal_re, sub_zero] at h
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h (Real.sqrt_pos.2 Real.pi_pos))
    (Real.exp_pos _)

private lemma lagPolynomial_ne_zero (P : ℂ[X]) (hP : P ≠ 0) (x : ℝ) :
    lagPolynomial P x ≠ 0 := by
  unfold lagPolynomial
  apply mul_ne_zero
  · rwa [add_comm, Polynomial.comp_X_add_C_ne_zero_iff]
  · have hmap : P.map (starRingEnd ℂ) ≠ 0 := Polynomial.map_ne_zero hP
    have hlin : (Polynomial.C (x:ℂ)-Polynomial.X).natDegree = 1 := by
      rw [← neg_sub, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    intro h
    rcases Polynomial.comp_eq_zero_iff.mp h with hp | ⟨_,hh⟩
    · exact hmap hp
    · apply absurd (congrArg Polynomial.natDegree hh)
      simp [hlin]

theorem sliceFactor_ne_zero (P : ℂ[X]) (hP : P ≠ 0) (x : ℝ) : sliceFactor P x ≠ 0 := by
  intro h
  have hg : ∀ t : ℝ, lagKernel P x t = 0 := by
    intro t
    have hh := inversion_of_wigner_factorization P (sliceFactor P x) x
      (Real.sqrt Real.pi) (wigner_factorization P x) t
    simpa [h,weightedFourier] using hh
  have hB : ∀ t : ℝ, (lagPolynomial P x).eval (t:ℂ) = 0 := by
    intro t
    rw [lagPolynomial_eval]
    exact (mul_eq_zero.mp (hg t)).resolve_left (Complex.exp_ne_zero _)
  have hinf := Set.infinite_range_of_injective (Complex.ofReal_injective)
  apply lagPolynomial_ne_zero P hP x
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply hinf.mono
  rintro _ ⟨t,rfl⟩
  exact hB t

/-- Nonnegative real Wigner slice plus a root of the actual state polynomial:
construct the degree-bounded nonzero real polynomial, the normalized measure,
and its zero characteristic function. -/
theorem root_to_wigner_slice_measure (P : ℂ[X]) (x u v : ℝ) (hP : P ≠ 0)
    (hn : ∀ p : ℝ, 0 ≤ (𝓕 (lagKernel P x) (p/Real.pi)).re)
    (hroot : P.eval ((u:ℂ)+v*I)=0) :
    ∃ V : ℝ[X], V ≠ 0 ∧ (∀ q, 0 ≤ V.eval q) ∧ V.natDegree ≤ 2*P.natDegree ∧
      IsProbabilityMeasure (sliceMeasure V v) ∧ charFun (sliceMeasure V v) (2*(x-u)) = 0 := by
  let V := sliceFactor P x
  have hv := sliceFactor_ne_zero P hP x
  have hn' := sliceFactor_nonnegative P x hn
  refine ⟨V, hv, hn', sliceFactor_degree P x, ?_⟩
  exact root_to_probability_charFun P V x u v
    (by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne') hn' hv (wigner_factorization P x) hroot

end WignerSlicePolynomial
