import Campaign.WignerLinearEllipse
import Campaign.WignerGaussianNormalForm
import Campaign.WignerPolynomialCenter

/-! Sharp sign-radius inequality for every one-dimensional polynomial
times an arbitrary decaying complex Gaussian. The geometric hypotheses
refer only to the original Wigner integral and one physical disk. -/
noncomputable section
namespace WignerSharpPolynomial
open Complex Polynomial WignerFiniteSharp WignerExtremizer WignerGaussianNormalForm

private def S (s k : ℝ) : ℂ := ⟨(s⁻¹+s)/2, k/s/2⟩
private def T (s k : ℝ) : ℂ := ⟨(s⁻¹-s)/2, k/s/2⟩

private theorem det (s k : ℝ) (hs : 0<s) : ‖S s k‖^2 - ‖T s k‖^2 = 1 := by
  simp only [Complex.sq_norm, Complex.normSq_apply,S,T]
  field_simp
  ring

private theorem physical_norm (s k x p : ℝ) :
    ‖WignerLinearEllipse.linear (S s k) (T s k) (⟨x,p⟩:ℂ)‖^2 =
      (x/s)^2+(s*p+k*x/s)^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,WignerLinearEllipse.linear,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re, Complex.conj_im,S,T]
  ring

private theorem nonzero_of_negative (P : ℂ[X])
    (hn : ∃ x p : ℝ, (wigner (gaussianState P) x p).re < 0) : P ≠ 0 := by
  rintro rfl
  obtain ⟨x,p,h⟩ := hn
  simp [wigner,gaussianState] at h

private theorem centered_polynomial (P : ℂ[X]) (r : ℝ) (hr : 0<r)
    (neg : ∃ x p : ℝ, (wigner (gaussianState P) x p).re < 0)
    (s k x₀ p₀ : ℝ) (hs : 0<s)
    (cover : ∀ x p : ℝ, (wigner (gaussianState P) x p).re < 0 →
      ((x-x₀)/s)^2+(s*(p-p₀)+k*(x-x₀)/s)^2 ≤ r^2) :
    1/2 ≤ r^2 ∧ (r^2 ≤ 31/60 → P.natDegree=1) := by
  let Q := WignerPolynomialCenter.atCenter P x₀ p₀
  obtain ⟨negQ,coverQ⟩ := WignerPolynomialCenter.atCenter_cover P x₀ p₀
    (fun x p => (x/s)^2+(s*p+k*x/s)^2 ≤ r^2) neg cover
  obtain ⟨c,hc,eq⟩ := exists_rotated_eq Q (nonzero_of_negative _ negQ)
  have hneg : ∃ x p : ℝ, (wigner (gaussianState (rotated Q.natDegree c 1)) x p).re<0 := by
    simpa only [eq] using negQ
  have hcover (x p : ℝ) (hn : (wigner (gaussianState (rotated Q.natDegree c 1)) x p).re<0) :
      ‖WignerLinearEllipse.linear (S s k) (T s k) (⟨x,p⟩:ℂ)‖^2 ≤ r^2 := by
    rw [eq] at hn
    rw [physical_norm]
    exact coverQ x p hn
  have h := WignerLinearEllipse.linear_ellipse _ c hc _ _ (det s k hs) hr hneg hcover
  simpa only [Q,WignerPolynomialCenter.atCenter_degree] using h

/-- In units ℏ = 1, every non-Gaussian polynomial–Gaussian pure state
with its nonempty negative set contained in an arbitrary disk has
r² ≥ 1/2. In the specified near-equality range its polynomial has
degree one. No finite cutoff, covariance, or extra sign assumptions. -/
theorem sharp_disk (P : ℂ[X]) (a b d : ℂ) (ha : 0<a.re)
    (xC pC r : ℝ) (hr : 0<r)
    (negative : ∃ x p : ℝ, (wigner (generalGaussian P a b d) x p).re < 0)
    (cover : ∀ x p : ℝ, (wigner (generalGaussian P a b d) x p).re < 0 →
      (x-xC)^2+(p-pC)^2 ≤ r^2) :
    1/2 ≤ r^2 ∧ (r^2 ≤ 31/60 → P.natDegree=1) := by
  have hP : P ≠ 0 := by
    rintro rfl
    obtain ⟨x,p,h⟩ := negative
    simp [wigner,generalGaussian] at h
  obtain ⟨c,C,s,x₀,p₀,k,hc,hC,hs,eq⟩ := exists_wigner_normal_form P hP a b d ha
  let Q := rotated P.natDegree c 1
  have sig (x p : ℝ) : (wigner (generalGaussian P a b d) x p).re < 0 ↔
      (wigner (gaussianState Q) (s*(x-x₀)) ((p-p₀-k*x)/s)).re < 0 := by
    rw [eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero]
    exact (mul_neg_iff).trans (by simp [hC,hC.not_gt,Q])
  have negQ : ∃ x p : ℝ, (wigner (gaussianState Q) x p).re < 0 := by
    obtain ⟨x,p,h⟩ := negative
    exact ⟨_,_,(sig x p).mp h⟩
  have deg : Q.natDegree=P.natDegree := by
    by_cases hp : P.natDegree=0
    · obtain ⟨x,p,h⟩ := negQ
      change (wigner (gaussianState (rotated P.natDegree c 1)) x p).re<0 at h
      rw [hp,WignerAffineMode.rotated_zero] at h
      exact False.elim ((WignerAffineMode.nonnegative_constant _ _ _).not_gt h)
    · exact rotated_degree _ (Nat.pos_of_ne_zero hp) _ hc _
  let xc := s*(xC-x₀)
  let pc := (pC-p₀-k*xC)/s
  have bound (y v : ℝ) (hneg : (wigner (gaussianState Q) y v).re<0) :
      ((y-xc)/s)^2+(s*(v-pc)+k*(y-xc)/s)^2 ≤ r^2 := by
    let x := y/s+x₀
    let p := s*v+p₀+k*x
    have hy : s*(x-x₀)=y := by dsimp [x]; field_simp; ring
    have hv : (p-p₀-k*x)/s=v := by dsimp [p]; field_simp; ring
    have hg := cover x p ((sig x p).mpr (by rwa [hy,hv]))
    have h1 : (y-xc)/s=x-xC := by dsimp [x,xc]; field_simp; ring
    have h2 : s*(v-pc)+k*(y-xc)/s=p-pC := by dsimp [pc,xc,p,x]; field_simp; ring
    rwa [h1,h2]
  simpa only [deg] using centered_polynomial Q r hr negQ s k xc pc hs bound

#print axioms sharp_disk
end WignerSharpPolynomial
