import Campaign.WignerDegreePersistence
import Campaign.WignerExtremizer
import Campaign.WignerStripWidth
import Campaign.WignerGaussianMoment
import Campaign.WignerPolynomialFactorization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Real.Pi.Bounds

/-! The sharp sign-radius gap for finite Hermite superpositions in physical
coordinates (ℏ = 1). Rotations are the actual unit-circle phases on the
Hermite coefficients, and positivity is imposed on the usual Wigner integral. -/
noncomputable section
namespace WignerFiniteSharp

open Polynomial WignerHermiteRadii WignerHermiteZeros WignerDegreePersistence
open WignerSlicePolynomial WignerStripWidth MeasureTheory Complex Finset
open scoped FourierTransform

/-- The coefficient multiplying the probabilists' polynomial in a normalized
physical Hermite function is π^(-1/4) / √(k!). -/
def weight (c : ℕ → ℂ) (k : ℕ) : ℂ :=
  c k / Complex.ofReal (Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (k.factorial : ℝ))

theorem weight_ne_zero (c : ℕ → ℂ) {k : ℕ} (hc : c k ≠ 0) : weight c k ≠ 0 := by
  unfold weight
  apply div_ne_zero hc
  exact_mod_cast (show Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (k.factorial : ℝ) ≠ 0 by positivity)

/-- The polynomial He_k(√2 X) in the physical position coordinate. -/
def physicalHe (k : ℕ) : ℂ[X] :=
  ((realHermite k).map Complex.ofRealHom).comp (C (Complex.ofReal (Real.sqrt 2)) * X)

theorem physicalHe_degree (k : ℕ) : (physicalHe k).natDegree = k := by
  have h : Complex.ofReal (Real.sqrt 2) ≠ 0 := by exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)
  rw [physicalHe, natDegree_comp, natDegree_C_mul_X _ h, mul_one,
    natDegree_map_eq_of_injective Complex.ofReal_injective, natDegree_realHermite]

theorem physicalHe_eval (k : ℕ) (x : ℝ) :
    (physicalHe k).eval (x:ℂ) = Complex.ofReal (he k (Real.sqrt 2*x)) := by
  rw [physicalHe,eval_comp,eval_mul,eval_C,eval_X, ← Complex.ofReal_mul]
  change ((realHermite k).map Complex.ofRealHom).eval (Complex.ofRealHom _) = _
  rw [eval_map_apply, eval_realHermite]
  rfl

/-- Oscillator rotation of a finite normalized Hermite superposition, with
phase u = exp(-iθ) and common Gaussian separated. -/
def rotated (n : ℕ) (c : ℕ → ℂ) (u : Circle) : ℂ[X] :=
  ∑ k ∈ range (n+1), C (weight c k * (u:ℂ)^k) * physicalHe k

theorem rotated_eval (n : ℕ) (c : ℕ → ℂ) (u : Circle) (x : ℝ) :
    (rotated n c u).eval (x:ℂ) =
      forward n (fun k => weight c k * Complex.ofReal (he k (Real.sqrt 2*x))) u := by
  simp only [rotated,forward,eval_finsetSum,eval_mul,eval_C,physicalHe_eval]
  apply sum_congr rfl
  intro k _
  ring

theorem rotated_degree (n : ℕ) (hn : 0<n) (c : ℕ → ℂ) (hc : c n ≠ 0) (u : Circle) :
    (rotated n c u).natDegree = n := by
  let t := fun k => C (weight c k * (u:ℂ)^k) * physicalHe k
  have low : (∑ k ∈ range n, t k).natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro k hk
    have := mem_range.mp hk
    exact (natDegree_C_mul_le _ _).trans ((physicalHe_degree k).le.trans (by omega))
  have high : (t n).natDegree = n := by
    change (C (weight c n*(u:ℂ)^n) * physicalHe n).natDegree=n
    rw [natDegree_C_mul (mul_ne_zero (weight_ne_zero c hc) (pow_ne_zero _ u.coe_ne_zero)),
      physicalHe_degree]
  change (∑ k ∈ range (n+1), t k).natDegree = n
  rw [sum_range_succ, natDegree_add_eq_right_of_natDegree_lt (by omega),high]

/-- The actual position wavefunction for the polynomial Gaussian state. -/
def gaussianState (P : ℂ[X]) (x : ℝ) : ℂ := Complex.ofReal (Real.exp (-x^2/2)) * P.eval (x:ℂ)

/-- Exact conversion of the conventional Wigner integral, including the
strictly positive physical normalization. -/
theorem wigner_eq_fourier_lag (P : ℂ[X]) (x p : ℝ) :
    WignerExtremizer.wigner (gaussianState P) x p =
      Complex.ofReal (Real.exp (-x^2)/Real.pi) * 𝓕 (lagKernel P x) (p/Real.pi) := by
  have hgauss (t : ℝ) :
      Complex.ofReal (Real.exp (-(x+t)^2/2)) * Complex.ofReal (Real.exp (-(x-t)^2/2)) =
      Complex.ofReal (Real.exp (-x^2)) * Complex.exp (-(t:ℂ)^2) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add,
      show -(x+t)^2/2 + -(x-t)^2/2 = -x^2 + -t^2 by ring, Real.exp_add, Complex.ofReal_mul]
    simp
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [WignerExtremizer.wigner, Real.fourier_eq']
  rw [show Complex.ofReal (Real.exp (-x^2)/Real.pi) =
    1/(Real.pi:ℂ)*Complex.ofReal (Real.exp (-x^2)) by push_cast; ring,
    mul_assoc]
  apply congrArg (fun q : ℂ => 1/(Real.pi:ℂ)*q)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [gaussianState, lagKernel, Complex.star_def, map_mul, Complex.conj_ofReal,
    RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_div, smul_eq_mul]
  have he : -(2:ℂ) * Real.pi * (p/Real.pi * t : ℂ) * I = -(2:ℂ)*p*t*I := by field_simp
  rw [he]
  linear_combination (P.eval ((x+t:ℝ):ℂ) * (starRingEnd ℂ) (P.eval ((x-t:ℝ):ℂ)) *
    Complex.exp (-(2:ℂ)*p*t*I)) * (hgauss t)

private theorem physical_fourier_nonneg (P : ℂ[X]) (x p : ℝ)
    (hw : 0 ≤ (WignerExtremizer.wigner (gaussianState P) x p).re) :
    0 ≤ (𝓕 (lagKernel P x) (p/Real.pi)).re := by
  rw [wigner_eq_fourier_lag, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hw
  exact nonneg_of_mul_nonneg_right hw (div_pos (Real.exp_pos _) Real.pi_pos)

/-- The two axis bounds from root strips. This lemma keeps the physical and
probabilists' coordinates related explicitly by √2. -/
theorem axes_of_root_strips (n : ℕ) (hn : 0<n) (c : ℕ → ℂ) (hc : c n ≠ 0)
    (b : Circle → ℝ) (A B d rho : ℝ) (hr : he n rho=0)
    (hbA : ∀ u, b u ≤ A) (hbB : ∃ u, b u=B)
    (hstrip : ∀ u z, (rotated n c u).IsRoot z → |z.re|+d ≤ b u) :
    d ≤ B ∧ rho/Real.sqrt 2+d ≤ A := by
  obtain ⟨u₀,hu₀⟩ := hbB
  have hd := rotated_degree n hn c hc u₀
  have hdpos : 0 < (rotated n c u₀).degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [hd]; exact hn)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ hdpos.ne'
  have hshort := hstrip u₀ z hz
  rw [hu₀] at hshort
  have hs : 0 < Real.sqrt 2 := by positivity
  refine ⟨by linarith [abs_nonneg z.re], ?_⟩
  have hbound := hermite_root_le_of_rotations n (weight c) (weight_ne_zero c hc)
    (Real.sqrt 2*(A-d)) (fun x hx t ht => ?_) rho hr
  · have := (div_le_iff₀ hs).mpr (by linarith [hbound] : rho ≤ (A-d)*Real.sqrt 2)
    linarith
  · intro hz'
    let u : Circle := ⟨t, mem_sphere_zero_iff_norm.mpr ht⟩
    let y := x/Real.sqrt 2
    have hy : Real.sqrt 2*y=x := by dsimp [y]; field_simp
    have hzy : (rotated n c u).IsRoot (y:ℂ) := by
      rw [IsRoot, rotated_eval, hy]
      exact hz'
    have hw := (hstrip u (y:ℂ) hzy).trans (hbA u)
    rw [Complex.ofReal_re] at hw
    have hyle : y ≤ A-d := by linarith [le_abs_self y]
    exact (not_le_of_gt hx) (hy ▸ mul_le_mul_of_nonneg_left hyle hs.le)

/-- The degree-two estimate uses the improved cosine minorant. -/
def clearance (n : ℕ) (mu : ℝ) : ℝ :=
  if n=2 then 3/(4*(mu/Real.sqrt 2)) else 1/mu

private theorem clearance_pos (n : ℕ) {mu : ℝ} (hmu : 0<mu) : 0<clearance n mu := by
  unfold clearance
  split_ifs <;> positivity

/-- Every polynomial-Gaussian Wigner slice that is nonnegative outside a
position strip forces each complex root into the strictly narrower strip. -/
theorem polynomial_root_strip (n : ℕ) (P : ℂ[X]) (hP : P ≠ 0) (hd : P.natDegree ≤ n)
    (b mu : ℝ) (hb : 0 ≤ b) (hmu : 0<mu)
    (hlast : IsGreatest {x : ℝ | he (n+2) x = 0} mu)
    (hw : ∀ x : ℝ, b < |x| → ∀ p : ℝ, 0 ≤ (WignerExtremizer.wigner (gaussianState P) x p).re)
    {z : ℂ} (hz : P.IsRoot z) : |z.re|+clearance n mu ≤ b := by
  apply interior_strip hb (clearance_pos n hmu)
  intro x hx
  have hroot : P.eval ((z.re:ℂ)+(z.im:ℂ)*I)=0 := by rwa [Complex.re_add_im]
  obtain ⟨V,hV,hVnn,hVdeg,hprob,hzero⟩ := root_to_wigner_slice_measure P x z.re z.im hP
    (fun p => physical_fourier_nonneg P x p (hw x hx p)) hroot
  obtain ⟨hfinite,hmoment⟩ := WignerGaussianMoment.slice_second_moment n mu hlast V
    (hVdeg.trans (Nat.mul_le_mul_left _ hd)) hVnn hV z.im
  let := hprob
  have hs : 0 < Real.sqrt 2 := by positivity
  have hmpos : 0 < mu / Real.sqrt 2 := div_pos hmu hs
  unfold clearance
  split_ifs
  · have hs' := sharp_zero_separation _ (x-z.re) _ hmpos hfinite hmoment hzero
    exact (div_le_div_of_nonneg_right Real.pi_gt_three.le (by positivity)).trans hs'
  · have hs' := zero_separation _ (x-z.re) _ hmpos hfinite hmoment hzero
    rw [show Real.sqrt 2 * (mu/Real.sqrt 2) = mu by field_simp] at hs'
    exact hs'

/-- A finite non-Gaussian Hermite state of rank at least two, in canonical
coordinates with ℏ=1. In each rotated coordinate the Wigner distribution
is nonnegative outside the corresponding position strip. A bounds all
strip half-widths from above and some strip has half-width B. -/
theorem finite_hermite_area_gap (n : ℕ) (hn : 2 ≤ n) (c : ℕ → ℂ) (hc : c n ≠ 0)
    (b : Circle → ℝ) (A B : ℝ) (hb : ∀ u, 0 ≤ b u) (hA : ∀ u, b u ≤ A)
    (hB : ∃ u, b u = B)
    (hw : ∀ u x, b u < |x| → ∀ p : ℝ,
      0 ≤ (WignerExtremizer.wigner (gaussianState (rotated n c u)) x p).re) :
    (31:ℝ)/60 < A*B := by
  obtain ⟨rho,hr,hprefix⟩ := greatest_with_positive_prefix (n-1)
  have hindex : n-1+1=n := by omega
  rw [hindex] at hr
  have hrpos : 0 < rho := by simpa using hprefix 1 (by omega)
  obtain ⟨mu,hm,hprefix'⟩ := greatest_with_positive_prefix (n+1)
  have hmpos : 0 < mu := by simpa using hprefix' 1 (by omega)
  have strip (u : Circle) (z : ℂ) (hz : (rotated n c u).IsRoot z) :
      |z.re| + clearance n mu ≤ b u := by
    have hd := rotated_degree n (by omega) c hc u
    have hne : rotated n c u ≠ 0 := by
      intro h
      rw [h,natDegree_zero] at hd
      omega
    exact polynomial_root_strip n _ hne hd.le (b u) mu (hb u) hmpos hm (hw u) hz
  obtain ⟨hmin,hmax⟩ := axes_of_root_strips n (by omega) c hc b A B
    (clearance n mu) rho hr.1 hA hB strip
  have hdelta : (31:ℝ)/60 < clearance n mu*(rho/Real.sqrt 2+clearance n mu) := by
    by_cases h : n=2
    · subst n
      have did : clearance 2 mu = 3*Real.sqrt 2/(4*mu) := by
        simp only [clearance,ite_true]
        field_simp
      rw [did]
      exact rank_two_radius_gap hr hm
    · simpa [clearance,h] using all_rank_radius_gap (by omega : 3 ≤ n) hr hm
  have hdpos := clearance_pos n hmpos
  calc
    _ < _ := hdelta
    _ ≤ B*A := mul_le_mul hmin hmax (by positivity) (hdpos.le.trans hmin)
    _ = _ := mul_comm _ _

#print axioms wigner_eq_fourier_lag
#print axioms polynomial_root_strip
#print axioms finite_hermite_area_gap
end WignerFiniteSharp
