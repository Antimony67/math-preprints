import Campaign.WignerFiniteSharp
import Campaign.WignerGaussianTranslation
import Campaign.WignerHermiteShift

/-! Rotation covariance of the actual finite Hermite Wigner integral. -/
noncomputable section
open Polynomial Finset Complex MeasureTheory ProbabilityTheory
open scoped Polynomial ComplexConjugate
namespace WignerFiniteRotation
open WignerHermiteShift WignerFiniteSharp WignerSlicePolynomial

private abbrev γ : Measure ℝ := gaussianReal 0 (1/2)
private abbrev c : ℂ := (Real.sqrt 2 : ℝ)

private theorem weighted_integrable (P : ℂ[X]) :
    Integrable (fun t : ℝ => P.eval (c*t)) γ := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa [Pi.add_def] using hp.add hq
  | monomial n a =>
    have hz : (0:ℂ).re ∈ interior (integrableExpSet id γ) := by
      simp [integrableExpSet_id_gaussianReal]
    have hi : Integrable (fun t : ℝ => (t:ℂ)^n) γ := by
      simpa using integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hz n
    simpa [mul_pow,mul_assoc] using hi.const_mul (a*c^n)

private def avg : ℂ[X] →ₗ[ℂ] ℂ where
  toFun P := ∫ t : ℝ, P.eval (c*t) ∂γ
  map_add' P Q := by
    simp only [eval_add]
    exact integral_add (weighted_integrable P) (weighted_integrable Q)
  map_smul' a P := by simp [integral_const_mul]

private theorem H_as_map (n : ℕ) :
    H n = (WignerGaussianMoment.H n).map ofRealHom := by
  simp only [H, WignerGaussianMoment.H, Polynomial.map_map]
  congr 1

private theorem H_real (n : ℕ) (x : ℝ) :
    (H n).eval (x:ℂ) = ((WignerGaussianMoment.H n).eval x : ℝ) := by
  rw [H_as_map]
  exact eval_map_apply (p := WignerGaussianMoment.H n) ofRealHom x

private theorem avg_real (P : ℝ[X]) :
    avg (P.map ofRealHom) =
    (Real.sqrt Real.pi : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * (WignerGaussianMoment.gauss P : ℂ)) := by
  change (∫ t : ℝ, (P.map ofRealHom).eval (c*t) ∂γ) = _
  rw [gaussian_convert]
  congr 1
  have er (t : ℝ) : Complex.exp (-(t:ℂ)^2) * (P.map ofRealHom).eval (c*t) =
      ((P.eval (Real.sqrt 2*t)*Real.exp (-(t^2)) : ℝ) : ℂ) := by
    rw [show c*(t:ℂ) = ofRealHom (Real.sqrt 2*t) by simp [c]]
    rw [eval_map_apply]
    push_cast
    change _ * ((P.eval (Real.sqrt 2*t) : ℝ) : ℂ) = _
    ring
  simp_rw [er]
  rw [integral_complex_ofReal,WignerGaussianMoment.rescale]
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (2:ℝ))
  push_cast
  field_simp

private theorem orthogonal {i j : ℕ} (hij : i ≠ j) : avg (H i * H j) = 0 := by
  have aux (m n : ℕ) (h : n < m) : avg (H m * H n) = 0 := by
    rw [H_as_map m,H_as_map n,← Polynomial.map_mul,avg_real,
      WignerGaussianMoment.gauss_H_orthogonal]
    · simp
    · rw [degree_eq_natDegree (WignerGaussianMoment.H_monic n).ne_zero,
        WignerGaussianMoment.H_natDegree]
      exact_mod_cast h
  rcases lt_or_gt_of_ne hij with h | h
  · rw [mul_comm]; exact aux _ _ h
  · exact aux _ _ h

private def pair (a b : ℂ) (m n : ℕ) : ℂ[X] :=
  (H m).comp (C a+X) * (H n).comp (C b-X)

private theorem reflected_pair {i j : ℕ} (hij : i ≠ j) :
    avg (H i * (H j).comp (-X)) = 0 := by
  change (∫ t : ℝ, (H i * (H j).comp (-X)).eval (c*t) ∂γ) = _
  have hh (t : ℝ) : (H j).eval (-(c*t)) = (-1:ℂ)^j*(H j).eval (c*t) := by
    rw [show c*(t:ℂ) = ((Real.sqrt 2*t : ℝ):ℂ) by push_cast; rfl, ← Complex.ofReal_neg,
      H_real, H_real]
    have hh := WignerHermiteZeros.he_neg j (Real.sqrt 2*t)
    rw [← WignerHermiteZeros.eval_realHermite, ← WignerHermiteZeros.eval_realHermite] at hh
    exact_mod_cast hh
  simp only [eval_mul,eval_comp,eval_neg,eval_X,hh]
  simp_rw [mul_left_comm ((H i).eval _), ← eval_mul]
  rw [integral_const_mul]
  change _ * avg (H i * H j) = 0
  rw [orthogonal hij, mul_zero]

private def coeff (a : ℂ) (m i : ℕ) : ℂ := (m.choose i : ℂ)*a^(m-i)

private theorem expand_pair (a b : ℂ) (m n : ℕ) :
    avg (pair a b m n) = ∑ i ∈ range (m+1), ∑ j ∈ range (n+1),
    (coeff a m i * coeff b n j) * avg (H i * (H j).comp (-X)) := by
  have hs : (H n).comp (C b-X) = ((H n).comp (C b+X)).comp (-X) := by
    rw [comp_assoc,add_comp,C_comp,X_comp, sub_eq_add_neg]
  simp only [pair, hs, hermite_shift, Polynomial.sum_comp, term, mul_comp, C_comp,
    Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change avg (C (coeff a m i)*H i*(C (coeff b n j)*(H j).comp (-X))) = _
  rw [show C (coeff a m i)*H i*(C (coeff b n j)*(H j).comp (-X)) =
    (coeff a m i * coeff b n j) • (H i * (H j).comp (-X)) by
      rw [Polynomial.smul_eq_C_mul, map_mul]; ring, map_smul]
  rfl

private theorem phase (u : Circle) {m n i : ℕ} (hm : i≤m) (hn : i≤n) :
    (u:ℂ)^(m-i)*(conj (u:ℂ))^(n-i) = (u:ℂ)^m * (conj (u:ℂ))^n := by
  have huv : (u:ℂ)*conj (u:ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, mul_inv_cancel₀ u.coe_ne_zero]
  calc
    _ = ((u:ℂ)^(m-i)*(conj (u:ℂ))^(n-i)) * ((u:ℂ)*(conj (u:ℂ)))^i := by simp [huv]
    _ = ((u:ℂ)^(m-i)*(u:ℂ)^i) * ((conj (u:ℂ))^(n-i)*(conj (u:ℂ))^i) := by
      rw [mul_pow]; ring
    _ = _ := by rw [← pow_add, ← pow_add, Nat.sub_add_cancel hm, Nat.sub_add_cancel hn]

theorem pair_rotate (a b : ℂ) (m n : ℕ) (u : Circle) :
    avg (pair ((u:ℂ)*a) ((conj (u:ℂ))*b) m n) =
      ((u:ℂ)^m*(conj (u:ℂ))^n)*avg (pair a b m n) := by
  rw [expand_pair, expand_pair, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  by_cases h : i=j
  · subst j
    have hphase := phase u (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
    simp only [coeff, mul_pow]
    linear_combination ((m.choose i:ℂ)*a^(m-i)*(n.choose i:ℂ)*b^(n-i)*
      avg (H i*(H i).comp (-X)))*hphase
  · simp [reflected_pair h]

private theorem physical_eval (k : ℕ) (z : ℂ) : (physicalHe k).eval z = (H k).eval (c*z) := by
  rw [H_as_map,physicalHe,eval_comp,eval_mul,eval_C,eval_X]
  rfl

private theorem physical_fixed (k : ℕ) : (physicalHe k).map (starRingEnd ℂ) = physicalHe k := by
  have rr : (starRingEnd ℂ).comp ofRealHom = ofRealHom := by ext; simp
  simp [physicalHe, Polynomial.map_comp, Polynomial.map_map, rr]

private def coeffs (b : ℕ → ℂ) (u : Circle) (k : ℕ) : ℂ := weight b k*(u:ℂ)^k

private def paired (N : ℕ) (b : ℕ → ℂ) (u : Circle) (a d : ℂ) : ℂ[X] :=
  ∑ k ∈ range (N+1), ∑ l ∈ range (N+1),
    C (coeffs b u k * conj (coeffs b u l)) * pair a d k l

private theorem eval_paired (N : ℕ) (b : ℕ → ℂ) (u : Circle) (z : ℂ) (t : ℝ) :
    (lagPolynomial (rotated N b u) z.re).eval ((t:ℂ) - I*z.im) =
    (paired N b u (c*conj z) (c*z)).eval (c*t) := by
  have ha : c*((z.re:ℂ)+((t:ℂ)-I*z.im)) = c*conj z+c*t := by
    rw [show conj z = (z.re:ℂ) - z.im*I by
      rw [← Complex.conj_ofReal z.re, ← Complex.conj_ofReal z.im]
      apply Complex.ext <;> simp]
    ring
  have hd : c*((z.re:ℂ)-((t:ℂ)-I*z.im)) = c*z-c*t := by
    linear_combination c * (Complex.re_add_im z)
  simp only [lagPolynomial, eval_mul, eval_comp, eval_add, eval_sub, eval_C, eval_X,
    rotated, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, physical_fixed,
    eval_finsetSum, physical_eval, ha, hd, paired, pair,
    Finset.sum_mul, Finset.mul_sum, coeffs]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change _ = _ * ((H i).eval (c*conj z+c*t) * (H j).eval (c*z-c*t))
  ring

private theorem factor_avg (N : ℕ) (b : ℕ → ℂ) (u : Circle) (z : ℂ) :
    (complexFactor (rotated N b u) z.re).eval (z.im : ℂ) =
    avg (paired N b u (c*conj z) (c*z)) := by
  rw [complexFactor,eval_comp,eval_mul,eval_C,eval_X,WignerGaussianTranslation.tilted_polynomial]
  change (∫ t : ℝ, _ ∂γ) = ∫ t : ℝ, _ ∂γ
  apply integral_congr_ae
  filter_upwards with t
  rw [show (t:ℂ)+(-2*I)*z.im/2 = (t:ℂ)-I*z.im by ring]
  exact eval_paired N b u z t

private theorem paired_avg (N : ℕ) (b : ℕ → ℂ) (u : Circle) (a d : ℂ) :
    avg (paired N b u a d) =
      ∑ i ∈ range (N+1), ∑ j ∈ range (N+1),
        (coeffs b u i*conj (coeffs b u j))*avg (pair a d i j) := by
  simp only [paired, map_sum, ← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]

private theorem factor_rot (N : ℕ) (b : ℕ → ℂ) (u : Circle) (z : ℂ) :
    (complexFactor (rotated N b u) z.re).eval (z.im : ℂ) =
    (complexFactor (rotated N b 1) (conj (u:ℂ)*z).re).eval ((conj (u:ℂ)*z).im : ℂ) := by
  rw [factor_avg, factor_avg, paired_avg, paired_avg]
  simp only [map_mul, Complex.conj_conj]
  rw [show c*((u:ℂ)*conj z) = (u:ℂ)*(c*conj z) by ring,
    show c*(conj (u:ℂ)*z) = conj (u:ℂ)*(c*z) by ring]
  simp_rw [pair_rotate]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [coeffs]
  ring

/-- With phase u on the Hermite coefficients the phase-space argument rotates
by its complex conjugate. Both sides are the usual pure-state Wigner integral. -/
theorem wigner_rotated (N : ℕ) (b : ℕ → ℂ) (u : Circle) (z : ℂ) :
    WignerExtremizer.wigner (gaussianState (rotated N b u)) z.re z.im =
    WignerExtremizer.wigner (gaussianState (rotated N b 1))
      (conj (u:ℂ)*z).re (conj (u:ℂ)*z).im := by
  rw [wigner_eq_fourier_lag,wigner_eq_fourier_lag,fourier_eq_complexFactor,fourier_eq_complexFactor,
    factor_rot N b u z]
  have hu : Complex.normSq (conj (u:ℂ)*z) = Complex.normSq z := by simp
  have hex (x y : ℝ) : ((Real.exp (-x^2)/Real.pi : ℝ):ℂ) *
      (Real.sqrt Real.pi:ℂ)*Complex.exp (-(y:ℂ)^2) =
      (Real.sqrt Real.pi:ℂ)/(Real.pi:ℂ)*((Real.exp (-(x^2+y^2)):ℝ):ℂ) := by
    rw [neg_add,Real.exp_add]
    push_cast
    ring
  simp only [← mul_assoc]
  rw [hex,hex]
  have hs : (conj (u:ℂ)*z).re^2+(conj (u:ℂ)*z).im^2 = z.re^2+z.im^2 := by
    simpa only [Complex.normSq_apply, sq] using hu
  rw [hs]

end WignerFiniteRotation
