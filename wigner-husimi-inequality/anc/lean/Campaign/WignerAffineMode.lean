import Campaign.WignerFiniteSharp
import Campaign.WignerPolynomialFactorization

/-! Exact Wigner distribution and negative disk of an affine polynomial
times a centered Gaussian, in units ℏ=1. -/
noncomputable section
namespace WignerAffineMode

open Polynomial Complex Set Finset WignerFiniteSharp WignerHermiteRadii
open WignerSlicePolynomial WignerExtremizer

def affineState (a b : ℂ) (x : ℝ) : ℂ :=
  (a+b*(x:ℂ)) * Complex.ofReal (Real.exp (-x^2/2))

private def affinePoly (a b : ℂ) : ℂ[X] := C a + C b * X

private theorem affine_eq (a b : ℂ) : affineState a b = gaussianState (affinePoly a b) := by
  funext x
  simp only [affineState,gaussianState,affinePoly,eval_add,eval_mul,eval_C,eval_X]
  ring

private theorem quadratic_moment (P : ℂ[X]) (hp : P.natDegree ≤ 2) (z : ℂ) :
    (momentTransform P).eval z =
      P.coeff 0 + P.coeff 1*(z/2) + P.coeff 2*(1/2+z^2/4) := by
  rw [momentTransform,eval_finsetSum]
  have h := Finset.sum_subset (s₁ := range (P.natDegree+1)) (s₂ := range 3)
    (f := fun k => (C (P.coeff k)*momentPolynomial k).eval z)
    (range_mono (by omega)) (fun k hk hsk => by
      have hkn : P.natDegree < k := by simp only [Finset.mem_range,not_lt] at hsk; omega
      simp [coeff_eq_zero_of_natDegree_lt hkn])
  rw [h]
  simp [sum_range_succ,momentPolynomial,derivative_mul]
  ring

private theorem lag_affine (a b : ℂ) (x : ℝ) :
    lagPolynomial (affinePoly a b) x =
      C ((a+b*x)*((starRingEnd ℂ) a + (starRingEnd ℂ) b*x)) +
      C (b*((starRingEnd ℂ) a + (starRingEnd ℂ) b*x) - (a+b*x)*(starRingEnd ℂ) b) * X +
      C (-(b*(starRingEnd ℂ) b))*X^2 := by
  simp [lagPolynomial,affinePoly]
  ring

private theorem affine_factor (a b : ℂ) (x p : ℝ) :
    (complexFactor (affinePoly a b) x).eval (p:ℂ) =
      Complex.ofReal (‖a+b*((x:ℂ)-p*I)‖^2-‖b‖^2/2) := by
  let L := lagPolynomial (affinePoly a b) x
  have hform := lag_affine a b x
  have hd : L.natDegree ≤ 2 := by
    rw [show L = _ from hform]
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · rw [natDegree_C]; decide
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  rw [complexFactor,eval_comp,eval_mul,eval_C,eval_X]
  change (momentTransform L).eval _ = _
  rw [quadratic_moment L hd]
  dsimp only [L]
  rw [hform]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num
  have norm_id (w : ℂ) : (‖w‖^2 : ℝ) = normSq w := Complex.sq_norm w
  simp only [← ofReal_pow, norm_id, normSq_eq_conj_mul_self]
  simp only [map_add,map_mul,map_sub,conj_ofReal,conj_I]
  ring_nf

/-- The exact complex value of the conventional Wigner integral; its real
polynomial factor uses x−ip for the convention of `WignerExtremizer.wigner`. -/
theorem wigner_affine (a b : ℂ) (x p : ℝ) :
    wigner (affineState a b) x p =
      Complex.ofReal (Real.exp (-(x^2+p^2))/Real.sqrt Real.pi *
        (‖a+b*((x:ℂ)-p*I)‖^2-‖b‖^2/2)) := by
  rw [affine_eq,wigner_eq_fourier_lag,fourier_eq_complexFactor,affine_factor]
  have hπ : Real.sqrt Real.pi ≠0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hnorm : Real.exp (-x^2)/Real.pi * Real.sqrt Real.pi * Real.exp (-p^2) =
      Real.exp (-(x^2+p^2))/Real.sqrt Real.pi := by
    rw [neg_add,Real.exp_add]
    field_simp
    exact Real.sq_sqrt Real.pi_pos.le
  rw [show Complex.exp (-(p:ℂ)^2)=Complex.ofReal (Real.exp (-p^2)) by simp]
  norm_cast
  linear_combination (‖a+b*((x:ℂ)-p*I)‖^2-‖b‖^2/2)*hnorm

private theorem affine_sq (a b : ℂ) (hb : b ≠0) (x p : ℝ) :
    ‖a+b*((x:ℂ)-p*I)‖^2 =
      ‖b‖^2*((x+(a/b).re)^2 + (p-(a/b).im)^2) := by
  have hf : a+b*((x:ℂ)-p*I) = b*((a/b)+(x-p*I)) := by field_simp
  rw [hf,norm_mul,mul_pow,Complex.sq_norm (a/b+_)]
  congr 1
  simp [Complex.normSq_apply]
  ring

/-- For b ≠ 0 the negative set is precisely the open disk of squared radius
one half centered at (−Re(a/b), Im(a/b)). -/
theorem negative_iff_disk (a b : ℂ) (hb : b ≠ 0) (x p : ℝ) :
    (wigner (affineState a b) x p).re < 0 ↔
      (x+(a/b).re)^2+(p-(a/b).im)^2 < 1/2 := by
  have hpos := div_pos (Real.exp_pos (-(x^2+p^2))) (Real.sqrt_pos.mpr Real.pi_pos)
  rw [wigner_affine,ofReal_re]
  nth_rw 1 [←mul_zero (Real.exp (-(x^2+p^2))/Real.sqrt Real.pi)]
  rw [mul_lt_mul_iff_right₀ hpos,affine_sq a b hb,sub_neg]
  have hn : 0 < ‖b‖^2 := pow_pos (norm_pos_iff.mpr hb) 2
  rw [show ‖b‖^2/2 = ‖b‖^2*(1/2) by ring,mul_lt_mul_iff_right₀ hn]

/-- The rank-zero case includes the zero function. -/
theorem nonnegative_constant (a : ℂ) (x p : ℝ) : 0 ≤ (wigner (affineState a 0) x p).re := by
  rw [wigner_affine,ofReal_re]
  simp
  positivity

/-- For any unit normal the containing strip must cover the disk's radius
and the displacement of its center along that normal. -/
theorem projected_half_width (a b : ℂ) (hb : b≠0) (nx np B : ℝ)
    (hunit : nx^2 + np^2 = 1)
    (hcover : ∀ x p : ℝ, (wigner (affineState a b) x p).re < 0 → |nx*x+np*p| ≤ B) :
    |nx*(-(a/b).re) + np*(a/b).im| + 1/Real.sqrt 2 ≤ B := by
  let d := nx*(-(a/b).re) + np*(a/b).im
  let r : ℝ := 1/Real.sqrt 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrs : r^2 = 1/2 := by dsimp [r]; rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have projected (t : ℝ) (ht : |t|<r) : |d+t| ≤ B := by
    have hts := (sq_lt_sq₀ (abs_nonneg t) hr.le).mpr ht
    rw [sq_abs,hrs] at hts
    let x := -(a/b).re + t*nx
    let p := (a/b).im + t*np
    have hs : (x+(a/b).re)^2+(p-(a/b).im)^2 = t^2 := by
      dsimp [x,p]
      linear_combination t^2*hunit
    have hd : nx*x+np*p = d+t := by
      dsimp [x,p,d]
      linear_combination t*hunit
    rw [←hd]
    exact hcover x p ((negative_iff_disk a b hb x p).mpr (hs.trans_lt hts))
  have hdB : |d| ≤ B := by simpa using projected 0 (by simpa using hr)
  change |d|+r ≤ B
  by_contra! hbad
  let t := (B-|d|+r)/2
  have htp : 0 ≤ t := by dsimp [t]; linarith
  have hts : t<r := by dsimp [t]; linarith
  have htl : B < |d|+t := by dsimp [t]; linarith
  by_cases hd : 0 ≤ d
  · have h := (abs_le.mp (projected t (by simpa [abs_of_nonneg htp] using hts))).2
    rw [abs_of_nonneg hd] at htl
    linarith
  · have h := (abs_le.mp (projected (-t) (by simpa [abs_of_nonneg htp] using hts))).1
    rw [abs_of_neg (lt_of_not_ge hd)] at htl
    linarith

theorem vertical_half_width (a b : ℂ) (hb : b≠0) (B : ℝ) (_hB : 0≤B)
    (hc : ∀ x p : ℝ, (wigner (affineState a b) x p).re < 0 → |p|≤B) :
    1/Real.sqrt 2 ≤ B := by
  have h := projected_half_width a b hb 0 1 B (by norm_num) (by simpa using hc)
  simp only [zero_mul,one_mul,zero_add] at h
  linarith [abs_nonneg (a/b).im]

/-- An ellipse with arbitrary orientation contains the disk only when its
short semiaxis also covers the displacement projected onto its short axis,
and its area divided by π is at least 1/2. -/
theorem oriented_ellipse_bounds (a b : ℂ) (hb : b≠0) (nx np A B : ℝ)
    (hunit : nx^2 + np^2 = 1) (hB : 0<B) (hAB : B≤A)
    (hcover : ∀ x p : ℝ, (wigner (affineState a b) x p).re < 0 →
      ((-np*x+nx*p)/A)^2 + ((nx*x+np*p)/B)^2 ≤ 1) :
    |nx*(-(a/b).re) + np*(a/b).im| + 1/Real.sqrt 2 ≤ B ∧ (1:ℝ)/2 ≤ A*B := by
  have hs := projected_half_width a b hb nx np B hunit (fun x p hp => by
    have h := hcover x p hp
    have hsq : |(nx*x+np*p)/B|^2 ≤ 1^2 := by rw [sq_abs]; nlinarith [sq_nonneg ((-np*x+nx*p)/A)]
    have hu := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hsq
    rwa [abs_div,abs_of_pos hB,div_le_one hB] at hu)
  refine ⟨hs,?_⟩
  have hwidth : 1/Real.sqrt 2 ≤ B := by linarith [abs_nonneg (nx*(-(a/b).re) + np*(a/b).im)]
  calc
    (1:ℝ)/2 = (1/Real.sqrt 2)^2 := by rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num
    _ ≤ B^2 := pow_le_pow_left₀ (by positivity) hwidth _
    _ ≤ A*B := by simpa [pow_two] using mul_le_mul_of_nonneg_right hAB hB.le

/-- An origin-centered axis-aligned ellipse containing the negative set
must have short semiaxis at least 1/√2. The disk can be off center. -/
theorem ellipse_short_axis (a b : ℂ) (hb : b≠0) (A B : ℝ) (hB : 0<B)
    (hcover : ∀ x p : ℝ, (wigner (affineState a b) x p).re < 0 →
      (x/A)^2+(p/B)^2 ≤ 1) : 1/Real.sqrt 2 ≤ B := by
  apply vertical_half_width a b hb B hB.le
  intro x p hp
  have hc := hcover x p hp
  have hsq : |p/B|^2 ≤ 1^2 := by rw [sq_abs]; nlinarith [sq_nonneg (x/A)]
  have hu := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hsq
  rwa [abs_div,abs_of_pos hB,div_le_one hB] at hu

theorem ellipse_area_bound (a b : ℂ) (hb : b≠0) (A B : ℝ) (hB : 0<B) (hAB : B≤A)
    (hcover : ∀ x p : ℝ, (wigner (affineState a b) x p).re < 0 →
      (x/A)^2+(p/B)^2 ≤ 1) : (1:ℝ)/2 ≤ A*B := by
  have hs := ellipse_short_axis a b hb A B hB hcover
  calc
    (1:ℝ)/2 = (1/Real.sqrt 2)^2 := by rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; norm_num
    _ ≤ B^2 := pow_le_pow_left₀ (by positivity) hs _
    _ ≤ A*B := by simpa [pow_two] using mul_le_mul_of_nonneg_right hAB hB.le

theorem rotated_zero (c : ℕ → ℂ) (u : Circle) :
    gaussianState (rotated 0 c u) = affineState (weight c 0) 0 := by
  funext x
  simp [gaussianState,rotated_eval,WignerDegreePersistence.forward,affineState,mul_comm]

theorem rotated_one (c : ℕ → ℂ) (u : Circle) :
    gaussianState (rotated 1 c u) = affineState (weight c 0)
      (weight c 1 * (u:ℂ) * Complex.ofReal (Real.sqrt 2)) := by
  funext x
  simp [gaussianState,rotated_eval,WignerDegreePersistence.forward,affineState,sum_range_succ]
  ring

#print axioms wigner_affine
#print axioms negative_iff_disk
#print axioms ellipse_area_bound
#print axioms oriented_ellipse_bounds
end WignerAffineMode
