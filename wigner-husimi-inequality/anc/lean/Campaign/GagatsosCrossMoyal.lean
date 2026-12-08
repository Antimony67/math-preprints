import Campaign.GagatsosPacketCovariance
import Campaign.WignerHusimiMass

/-! Moyal's squared-mass identity for the actual arbitrary-dimensional cross-Wigner integral. -/
noncomputable section
namespace GagatsosCrossMoyal
open MeasureTheory WignerHusimi WignerPostselection
open scoped FourierTransform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem moyal (f g : E→ℂ) (fm : Measurable f) (gm : Measurable g) (hf : MemLp f 2) (hg : MemLp g 2) :
    (∫ q:E, ∫ p:E, ‖cross f g q p‖^2) = jac E * (∫ x:E,‖f x‖^2) * (∫ x:E,‖g x‖^2) := by
  let K (v : E × E) := ‖f v.2‖^2 * ‖g ((2:ℝ) • v.1-v.2)‖^2
  have fi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have gi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have km : Measurable K := by dsimp [K]; fun_prop
  have jint (y : E) : (∫q:E, K (q,y)) = ‖f y‖^2 * (jac E * ∫ x:E,‖g x‖^2) := by
    simp only [K,integral_const_mul,integral_double_sub (fun x:E => ‖g x‖^2) y,smul_eq_mul]
  have pos (q y : E) : ‖K (q,y)‖=K (q,y) := Real.norm_of_nonneg (by unfold K; positivity)
  have joint : Integrable K (volume.prod volume) := by
    rw [integrable_prod_iff' km.aestronglyMeasurable]
    constructor
    · refine ae_of_all _ fun y => ?_
      have s : Integrable (fun x:E => ‖g (x-y)‖^2) := by
        simpa only [sub_eq_add_neg,Function.comp_def] using ((measurePreserving_add_right volume (-y)).integrable_comp gi.1).2 gi
      exact (s.comp_smul (by norm_num : (2:ℝ)≠0)).const_mul (‖f y‖^2)
    · simp_rw [pos,jint]; exact fi.mul_const _
  have eq (q t : E) : ‖f (q+t)*star (g (q-t))‖^2= K (q,q+t) := by
    simp only [K,norm_mul,norm_star,mul_pow]
    rw [show (2:ℝ) • q-(q+t) = q-t by module]
  have inn : ∀ᵐ q:E, (∫p:E,‖cross f g q p‖^2)=∫y:E,K (q,y) := by
    filter_upwards [joint.prod_right_ae] with q hq
    let U (t:E) := f (q+t)*star (g (q-t))
    have u1 : Integrable U := (hf.comp_measurePreserving (measurePreserving_add_left volume q)).integrable_mul
      ((hg.comp_measurePreserving (volume.measurePreserving_sub_left q)).star)
    have u2 : MemLp U 2 := by
      apply (memLp_two_iff_integrable_sq_norm u1.1).2
      simp only [U,eq]
      exact ((measurePreserving_add_left volume q).integrable_comp hq.1).2 hq
    have pl := (fourier_square_mass U u1 u2).2
    change (∫p:E, ‖𝓕 U p‖^2) = _
    rw [pl]
    simp only [U,eq]
    exact integral_add_left_eq_self (fun y => K (q,y)) q
  rw [integral_congr_ae inn,integral_integral_swap (f:=fun q y:E => K (q,y)) joint]
  simp_rw [jint,integral_mul_const]
  ring
theorem even_origin (f g : E→ℂ) (he : ∀ x, g (-x)=g x) :
    cross f g 0 0 = ∫ x:E, f x*star (g x) := by
  rw [cross,Real.fourier_eq']
  simp [he]

/-- A centered Gaussian modulus rescales its L¹ mass to its Moyal L² mass.
The exponent may be any real quadratic form, including mixed position--momentum terms. -/
theorem gaussian_mass (f g : E→ℂ) (fm : Measurable f) (gm : Measurable g)
    (hf : MemLp f 2) (hg : MemLp g 2) (he : ∀ x, g (-x)=g x)
    (Q : E→E→ℝ) (hQ : ∀ q p, Q (Real.sqrt 2 • q) (Real.sqrt 2 • p)=2*Q q p)
    (shape : ∀ q p, ‖cross f g q p‖ = ‖cross f g 0 0‖*Real.exp (-Q q p)) :
    ‖∫ x:E, f x*star (g x)‖ * (∫q:E, ∫p:E, ‖cross f g q p‖) =
      (∫ x:E, ‖f x‖^2)*(∫ x:E, ‖g x‖^2) := by
  let a : ℝ := Real.sqrt 2
  let b : ℝ := (a^Module.finrank ℝ E)⁻¹
  let C := ‖cross f g 0 0‖
  have h (q p : E) : ‖cross f g q p‖^2 = C * ‖cross f g (a • q) (a • p)‖ := by
    rw [shape q p,shape (a • q) (a • p),hQ, mul_pow,←Real.exp_nat_mul]
    dsimp [C]
    rw [mul_neg]
    ring
  have hp (q : E) : (∫p:E, ‖cross f g q (a • p)‖) = b*(∫p:E, ‖cross f g q p‖) :=
    Measure.integral_comp_smul_of_nonneg volume (fun p:E => ‖cross f g q p‖) a (hR:=Real.sqrt_nonneg _)
  have hq : (∫q:E,∫p:E, ‖cross f g (a • q) p‖) = b*(∫q:E,∫p:E, ‖cross f g q p‖) :=
    Measure.integral_comp_smul_of_nonneg volume (fun q:E => ∫p:E, ‖cross f g q p‖) a (hR:=Real.sqrt_nonneg _)
  have hs := moyal f g fm gm hf hg
  simp_rw [h,integral_const_mul,hp,integral_const_mul,hq] at hs
  have bb : b*b = jac E := by
    dsimp [b,a,jac]
    rw [←mul_inv,←mul_pow,←sq,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [←even_origin f g he]
  change C*_=_ 
  have hj : 0 < jac E := by dsimp [jac]; positivity
  apply (mul_left_cancel₀ hj.ne')
  linear_combination hs - C*(∫q:E,∫p:E, ‖cross f g q p‖)*bb

end GagatsosCrossMoyal
