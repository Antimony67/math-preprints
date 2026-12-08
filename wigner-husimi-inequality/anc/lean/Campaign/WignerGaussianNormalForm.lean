import Campaign.WignerFiniteSharp

/-! Normalization of a complex polynomial times a Gaussian with strictly
positive quadratic decay. All Wigner transforms use the physical Fourier
kernel with ℏ = 1. -/
noncomputable section
namespace WignerGaussianNormalForm

open Polynomial Finset Complex MeasureTheory WignerFiniteSharp WignerExtremizer

private theorem physical_top (k : ℕ) : (physicalHe k).coeff k ≠ 0 := by
  have hn : physicalHe k ≠ 0 := by
    cases k with
    | zero => simp [physicalHe,WignerHermiteZeros.realHermite]
    | succ n =>
      intro h
      have e := physicalHe_degree (n+1)
      rw [h,natDegree_zero] at e
      omega
  nth_rw 2 [←physicalHe_degree k]
  rw [coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hn

private theorem polynomial_span (n : ℕ) (P : ℂ[X]) (hp : P.natDegree ≤ n) :
    ∃ v : ℕ → ℂ, ∑ k ∈ range (n+1), C (v k) * physicalHe k = P := by
  induction n generalizing P with
  | zero =>
    refine ⟨fun _ => P.coeff 0,?_⟩
    change (∑ k ∈ range 1, C (P.coeff 0) * physicalHe k) = P
    simp only [sum_range_one]
    rw [show physicalHe 0 = 1 by simp [physicalHe,WignerHermiteZeros.realHermite],mul_one]
    exact (eq_C_of_natDegree_eq_zero (by omega)).symm
  | succ n ih =>
    let a := P.coeff (n+1) / (physicalHe (n+1)).coeff (n+1)
    let R := P - C a * physicalHe (n+1)
    have hdeg : R.natDegree ≤ n := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      by_cases h : i=n+1
      · subst i
        simp [R,coeff_C_mul,a,div_mul_cancel₀ _ (physical_top _)]
      · have hi' : n+1 < i := by omega
        simp only [R, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi'),
          coeff_eq_zero_of_natDegree_lt ((physicalHe_degree _).trans_lt hi'), mul_zero, sub_zero]
    obtain ⟨w,hw⟩ := ih R hdeg
    let v := Function.update w (n+1) a
    refine ⟨v,?_⟩
    rw [sum_range_succ,show v (n+1)=a by simp [v]]
    have eq : ∑ k ∈ range (n+1), C (v k)*physicalHe k =
        ∑ k ∈ range (n+1), C (w k)*physicalHe k := by
      apply sum_congr rfl
      intro k hk
      simp [v,Function.update_of_ne (mem_range.mp hk).ne]
    rw [eq,hw]
    exact sub_add_cancel _ _

/-- Every nonzero complex polynomial has an actual finite normalized
Hermite expansion in canonical coordinates, with exactly its own degree. -/
theorem exists_rotated_eq (P : ℂ[X]) (hP : P≠0) :
    ∃ c : ℕ → ℂ, c P.natDegree ≠ 0 ∧ rotated P.natDegree c 1 = P := by
  let n := P.natDegree
  obtain ⟨w,hw⟩ := polynomial_span n P le_rfl
  let d : ℕ → ℂ := fun k => Complex.ofReal
    (Real.sqrt (Real.sqrt Real.pi)* Real.sqrt (k.factorial:ℝ))
  have hd (k : ℕ) : d k ≠ 0 := by
    dsimp only [d]
    exact_mod_cast (show Real.sqrt (Real.sqrt Real.pi)*Real.sqrt (k.factorial:ℝ)≠0 by positivity)
  let c := fun k => w k * d k
  have hwtop : w n ≠ 0 := by
    have hcf := congrArg (fun Q : ℂ[X] => Q.coeff n) hw
    rw [sum_range_succ,coeff_add,coeff_C_mul] at hcf
    have hlow : (∑ i ∈ range n, C (w i) * physicalHe i).coeff n = 0 := by
      rw [finsetSum_coeff]
      apply sum_eq_zero
      intro i hi
      rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt ((physicalHe_degree i).trans_lt (mem_range.mp hi)), mul_zero]
    intro h
    rw [hlow,h,zero_mul,add_zero] at hcf
    change 0 = P.coeff P.natDegree at hcf
    rw [coeff_natDegree] at hcf
    exact (leadingCoeff_ne_zero.mpr hP) hcf.symm
  refine ⟨c,mul_ne_zero hwtop (hd _),?_⟩
  change rotated n c 1 = P
  rw [←hw]
  apply sum_congr rfl
  intro k _
  have hweight : weight c k = w k := by
    change (w k * d k) / d k = w k
    exact mul_div_cancel_right₀ _ (hd k)
  simp [hweight]

/-- Spatial dilation and translation followed by a quadratic phase and a
linear modulation. The dilation carries no amplitude normalization. -/
def affineChirp (f : ℝ → ℂ) (s x₀ p₀ k x : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (p₀*x + k*x^2/2)*I) * f (s*(x-x₀))

/-- A constant complex factor scales a pure-state Wigner distribution by
its squared norm. -/
theorem wigner_const_mul (a : ℂ) (f : ℝ → ℂ) (x p : ℝ) :
    wigner (fun y => a*f y) x p = Complex.ofReal (‖a‖^2) * wigner f x p := by
  unfold wigner
  rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  rw [show (((starRingEnd ℂ) a)*a)*(1/((Real.pi:ℝ):ℂ)*
      (∫ t : ℝ, f (x+t)*star (f (x-t))*Complex.exp (Complex.ofReal (-2*p*t)*I))) =
      (1/((Real.pi:ℝ):ℂ))*((a*(starRingEnd ℂ) a)*
      ∫ t : ℝ, f (x+t)*star (f (x-t))*Complex.exp (Complex.ofReal (-2*p*t)*I)) by ring]
  apply congrArg (fun z : ℂ => 1/(Real.pi:ℂ)*z)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [Complex.star_def,map_mul]
  ring

/-- Exact covariance of the conventional Wigner integral under the above
map, including the Jacobian for the unnormalized spatial dilation. -/
theorem wigner_affineChirp (f : ℝ → ℂ) (s x₀ p₀ k x p : ℝ) (hs : 0<s) :
    wigner (affineChirp f s x₀ p₀ k) x p =
      Complex.ofReal (1/s)*wigner f (s*(x-x₀)) ((p-p₀-k*x)/s) := by
  let g := fun t : ℝ => f (s*(x-x₀)+t)*star (f (s*(x-x₀)-t)) *
    Complex.exp (Complex.ofReal (-2*((p-p₀-k*x)/s)*t)*I)
  have kernel (t : ℝ) :
      affineChirp f s x₀ p₀ k (x+t)*star (affineChirp f s x₀ p₀ k (x-t))*
        Complex.exp (Complex.ofReal (-2*p*t)*I) = g (s*t) := by
    have harg : (-2*((p-p₀-k*x)/s)*(s*t)) = (p₀*(x+t)+k*(x+t)^2/2) -
        (p₀*(x-t)+k*(x-t)^2/2) + (-2*p*t) := by field_simp; ring
    have hphase (a : ℝ) : star (Complex.exp (Complex.ofReal a*I)) =
        Complex.exp (-((a:ℂ)*I)) := by
      simp [← Complex.exp_conj]
    have ephase :
        Complex.exp (Complex.ofReal (p₀*(x+t)+k*(x+t)^2/2)*I) *
        Complex.exp (-(Complex.ofReal (p₀*(x-t)+k*(x-t)^2/2)*I)) *
        Complex.exp (Complex.ofReal (-2*p*t)*I) =
        Complex.exp (Complex.ofReal (-2*((p-p₀-k*x)/s)*(s*t))*I) := by
      rw [←Complex.exp_add,←Complex.exp_add,harg]
      congr 1
      push_cast
      ring
    simp only [g, affineChirp, star_mul, hphase]
    rw [show s*(x+t-x₀) = s*(x-x₀)+s*t by ring,
      show s*(x-t-x₀) = s*(x-x₀)-s*t by ring]
    linear_combination (f (s*(x-x₀)+s*t)*star (f (s*(x-x₀)-s*t)))*ephase
  unfold wigner
  simp_rw [kernel]
  change 1/(Real.pi:ℂ)*(∫ t : ℝ, g (s*t)) = Complex.ofReal (1/s)*(1/(Real.pi:ℂ)*∫ t, g t)
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hs),Complex.real_smul]
  push_cast
  ring

/-- A general polynomial Gaussian in the position coordinate. -/
def generalGaussian (P : ℂ[X]) (a b d : ℂ) (x : ℝ) : ℂ :=
  P.eval (x:ℂ)*Complex.exp (-a*(x:ℂ)^2/2 + b*x + d)

/-- The polynomial expressed in the recentered, rescaled coordinate. -/
def transportPoly (P : ℂ[X]) (s x₀ : ℝ) : ℂ[X] :=
  P.comp (C (Complex.ofReal s⁻¹)*X + C (Complex.ofReal x₀))

theorem transportPoly_degree (P : ℂ[X]) {s : ℝ} (hs : 0<s) (x₀ : ℝ) :
    (transportPoly P s x₀).natDegree = P.natDegree := by
  have hsc : Complex.ofReal s⁻¹ ≠ 0 := by exact_mod_cast (inv_ne_zero hs.ne')
  rw [transportPoly,natDegree_comp,natDegree_add_C,natDegree_C_mul_X _ hsc,mul_one]

theorem transportPoly_eval (P : ℂ[X]) {s : ℝ} (hs : 0<s) (x₀ x : ℝ) :
    (transportPoly P s x₀).eval (Complex.ofReal (s*(x-x₀))) = P.eval (x:ℂ) := by
  rw [transportPoly,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_C]
  congr 1
  norm_cast
  field_simp
  ring

/-- Removing the quadratic phase, modulation, and positive Gaussian width
preserves the polynomial degree. The formula includes the full scalar. -/
theorem generalGaussian_normalization (P : ℂ[X]) (a b d : ℂ) (ha : 0<a.re) :
    let s := Real.sqrt a.re
    let x₀ := b.re / a.re
    let K := Complex.exp (d+Complex.ofReal (a.re*x₀^2/2))
    let Q := transportPoly P s x₀
    generalGaussian P a b d = fun x =>
      K*affineChirp (gaussianState Q) s x₀ b.im (-a.im) x := by
  dsimp only
  funext x
  let s := Real.sqrt a.re
  let x₀ := b.re/a.re
  have hs : 0<s := Real.sqrt_pos.mpr ha
  have hs₂ : s^2=a.re := Real.sq_sqrt ha.le
  have hx₀ : a.re*x₀ = b.re := by dsimp [x₀]; field_simp
  have hreal : a.re*x₀^2/2 + -(s*(x-x₀))^2/2 = -a.re*x^2/2 + b.re*x := by
    rw [mul_pow,hs₂]
    linear_combination x*hx₀
  have hexponent : -a*(x:ℂ)^2/2 + b*x+d =
      (d+Complex.ofReal (a.re*x₀^2/2)) +
      Complex.ofReal (b.im*x + -a.im*x^2/2)*I +
      Complex.ofReal (-(s*(x-x₀))^2/2) := by
    calc
      _ = Complex.ofReal (-a.re*x^2/2+b.re*x) +
          Complex.ofReal (b.im*x + -a.im*x^2/2)*I + d := by
        push_cast
        linear_combination (-(x:ℂ)^2/2)*(a.re_add_im.symm) + (x:ℂ)*(b.re_add_im.symm)
      _ = _ := by rw [←hreal]; simp only [Complex.ofReal_add]; ring
  change P.eval (x:ℂ) * Complex.exp _ = Complex.exp _ *
    (Complex.exp _ * (Complex.ofReal (Real.exp (-(s*(x-x₀))^2/2)) *
      (transportPoly P s x₀).eval (Complex.ofReal (s*(x-x₀)))))
  rw [transportPoly_eval P hs, hexponent,Complex.exp_add,Complex.exp_add,Complex.ofReal_exp]
  ring

/-- A nonzero polynomial times any decaying complex Gaussian is exactly a
transformed normalized-basis Hermite superposition. The highest occupied
index equals the original polynomial degree. -/
theorem exists_normal_form (P : ℂ[X]) (hP : P≠0) (a b d : ℂ) (ha : 0<a.re) :
    ∃ (c : ℕ → ℂ) (K : ℂ) (s x₀ p₀ k : ℝ),
      c P.natDegree ≠ 0 ∧ K≠0 ∧ 0<s ∧ generalGaussian P a b d =
        fun x => K*affineChirp (gaussianState (rotated P.natDegree c 1)) s x₀ p₀ k x := by
  let s := Real.sqrt a.re
  let x₀ := b.re/a.re
  let K := Complex.exp (d+Complex.ofReal (a.re*x₀^2/2))
  let Q := transportPoly P s x₀
  have hs : 0<s := Real.sqrt_pos.mpr ha
  have hd : Q.natDegree=P.natDegree := transportPoly_degree P hs x₀
  have hQ : Q≠0 := by
    intro h
    have he (x : ℝ) : P.eval (x:ℂ)=0 := by
      have hx := transportPoly_eval P hs x₀ x
      change Q.eval _ = _ at hx
      simpa [h] using hx.symm
    have hcoeff := Polynomial.eq_zero_of_infinite_isRoot (p := P)
    apply hP
    apply hcoeff
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨x,rfl⟩
    exact he x
  obtain ⟨c,hc,hrep⟩ := exists_rotated_eq Q hQ
  rw [hd] at hc hrep
  refine ⟨c,K,s,x₀,b.im,-a.im,hc,Complex.exp_ne_zero _,hs,?_⟩
  rw [hrep]
  exact generalGaussian_normalization P a b d ha

/-- The Wigner function of the general state is a strictly positive multiple
of the canonical polynomial-Gaussian Wigner function in affine symplectic
coordinates. -/
theorem exists_wigner_normal_form (P : ℂ[X]) (hP : P≠0) (a b d : ℂ) (ha : 0<a.re) :
    ∃ (c : ℕ → ℂ) (C s x₀ p₀ k : ℝ), c P.natDegree ≠ 0 ∧ 0<C ∧ 0<s ∧
      ∀ x p : ℝ, wigner (generalGaussian P a b d) x p = Complex.ofReal C *
        wigner (gaussianState (rotated P.natDegree c 1)) (s*(x-x₀)) ((p-p₀-k*x)/s) := by
  obtain ⟨c,K,s,x₀,p₀,k,hc,hK,hs,eq⟩ := exists_normal_form P hP a b d ha
  refine ⟨c,‖K‖^2/s,s,x₀,p₀,k,hc,div_pos (pow_pos (norm_pos_iff.mpr hK) _) hs,hs,?_⟩
  intro x p
  rw [eq,wigner_const_mul,wigner_affineChirp _ _ _ _ _ _ _ hs]
  push_cast
  ring

#print axioms exists_rotated_eq
#print axioms wigner_affineChirp
#print axioms exists_wigner_normal_form
end WignerGaussianNormalForm
