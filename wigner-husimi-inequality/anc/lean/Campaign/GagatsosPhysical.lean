import Campaign.GagatsosGeneral
import Campaign.GagatsosVacuumOne
import Campaign.WignerPhysicalCoordinates

/-! General single-mode Wigner–Husimi estimates in the physical units ℏ=1.
The Husimi integral condition is stated on the actual nonnegative square root.
No pointwise regularity is required of an L² representative. -/
noncomputable section
namespace GagatsosPhysical
open MeasureTheory Complex GagatsosCoherentParity GagatsosFourierBound
open GagatsosVacuumOne WignerGaussianNormalForm

private abbrev s : ℝ := Real.sqrt Real.pi
private abbrev c : ℝ := Real.sqrt s
private theorem spos : 0<s := Real.sqrt_pos.mpr Real.pi_pos
private theorem cpos : 0<c := Real.sqrt_pos.mpr spos
private theorem ssq : s^2=Real.pi := Real.sq_sqrt Real.pi_pos.le
private theorem csq : c^2=s := Real.sq_sqrt spos.le

/-- Change the Gaussian width from the physical vacuum convention to the
unit Fourier Gaussian, preserving the mass. -/
def signal (ψ : ℝ→ℂ) (t : ℝ) := Complex.ofReal c*ψ (s*t)

theorem signal_memLp (ψ : ℝ→ℂ) (hψ : MemLp ψ 2) : MemLp (signal ψ) 2 := by
  have hm : AEStronglyMeasurable (fun t : ℝ => ψ (s*t)) volume :=
    hψ.aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume spos.ne')
  have hd : MemLp (fun t : ℝ => ψ (s*t)) 2 := (memLp_two_iff_integrable_sq_norm hm).mpr
    (((memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ).comp_mul_left' spos.ne')
  exact hd.const_mul _

theorem signal_mass (ψ : ℝ→ℂ) : (∫ t : ℝ, ‖signal ψ t‖^2) = ∫ t : ℝ, ‖ψ t‖^2 := by
  simp only [signal,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cpos,mul_pow,csq,integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun t => ‖ψ t‖^2), abs_of_pos (inv_pos.mpr spos),smul_eq_mul]
  field_simp [spos.ne']

/-- Actual physical Wigner integral at the scaled point. -/
theorem wigner_scaling (ψ : ℝ→ℂ) (a k : ℝ) :
    WignerExtremizer.wigner ψ (s*a) (s*k) =
      (1/(Real.pi:ℂ))*WignerHusimi.wigner (signal ψ) a k := by
  have rep : signal ψ = fun t => (c:ℂ)*affineChirp ψ s 0 0 0 t := by funext t; simp [signal,affineChirp]
  have e := WignerPhysicalCoordinates.fourier_coordinates (signal ψ) a (Real.pi*k)
  rw [mul_div_cancel_left₀ _ Real.pi_ne_zero] at e
  conv_lhs at e => rw [rep,wigner_const_mul,wigner_affineChirp _ _ _ _ _ _ _ spos]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos cpos,csq,sub_zero,zero_mul] at e
  rw [show Real.pi*k/s=s*k by rw [←ssq]; field_simp [spos.ne'],
    ←mul_assoc,←Complex.ofReal_mul, mul_one_div_cancel spos.ne',Complex.ofReal_one,one_mul] at e
  exact e

/-- In the symmetric Weyl phase convention the modulus of A is the modulus
of the genuine physical Gaussian overlap divided by π^(1/4). -/
theorem overlap_scaling (ψ : ℝ→ℂ) (a k : ℝ) :
    O (signal ψ) (a,k) = ((1/c:ℝ):ℂ)*overlap ψ (s*a) (s*k) := by
  let J := fun x : ℝ => ψ x*Complex.exp (-(x-(s*a):ℂ)^2/2-I*(s*k)*x)
  have exp_eq (t : ℝ) : WignerHusimi.window a k t =
      Complex.exp (-(s*t-(s*a):ℂ)^2/2-I*(s*k)*(s*t)) := by
    unfold WignerHusimi.window
    congr 1
    simp only [Real.norm_eq_abs,sq_abs,RCLike.inner_apply,conj_trivial]
    push_cast
    have st : Real.pi=(s:ℂ)^2 := by exact_mod_cast ssq.symm
    rw [st]
    ring
  have eq : O (signal ψ) (a,k) = c*∫ t : ℝ, J (s*t) := by
    rw [O,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    simp only [signal,J,exp_eq,Complex.ofReal_mul]
    ring
  rw [eq,Measure.integral_comp_mul_left J s,abs_of_pos (inv_pos.mpr spos),Complex.real_smul]
  rw [show overlap ψ (s*a) (s*k) = ∫ t : ℝ,J t by simp only [J,overlap,Complex.ofReal_mul]]
  change (c:ℂ)*(((s⁻¹:ℝ):ℂ)*(∫ t : ℝ, J t)) = ((1/c:ℝ):ℂ)*(∫ t : ℝ, J t)
  rw [←mul_assoc,←Complex.ofReal_mul]
  congr 2
  field_simp [spos.ne',cpos.ne']
  nlinarith only [csq]

private def sqrtQ (ψ : ℝ→ℂ) (u : Phase) : ℝ := Real.sqrt (Q ψ u.1 u.2)

theorem husimi_scaling (ψ : ℝ→ℂ) (u : Phase) :
    ‖A (signal ψ) u‖ = Real.sqrt (2*Real.pi)*sqrtQ ψ (s • u) := by
  rcases u with ⟨a,k⟩
  rw [A,norm_mul,cis_norm,one_mul,overlap_scaling,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr cpos)]
  change _ = Real.sqrt (2*Real.pi)*Real.sqrt (‖overlap ψ (s*a) (s*k)‖^2/(2*Real.pi*s))
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (show 0≤2*Real.pi by positivity)]
  change 1/c*_ = _*(_/(_*c))
  field_simp [cpos.ne']

private theorem scaled_integral (F : Phase→ℝ) :
    (∫ u : Phase, F (s • u)) = Real.pi⁻¹ * ∫ u, F u := by
  rw [Measure.integral_comp_smul_of_nonneg volume F s (hR:=spos.le)]
  simp [Module.finrank_prod,ssq,smul_eq_mul]

theorem amplitude_integral (ψ : ℝ→ℂ) :
    (∫ u : Phase, ‖A (signal ψ) u‖) =
      (Real.sqrt (2*Real.pi)/Real.pi)*(∫ u : Phase, Real.sqrt (Q ψ u.1 u.2)) := by
  simp_rw [husimi_scaling]
  rw [integral_const_mul,scaled_integral]
  change _ = _ * ∫ u : Phase,sqrtQ ψ u
  ring

private theorem amp_integrable (ψ : ℝ→ℂ) (hf : MemLp ψ 2)
    (hi : Integrable (sqrtQ ψ)) : Integrable (A (signal ψ)) := by
  apply (integrable_norm_iff (A_memLp (signal ψ) (signal_memLp ψ hf)).aestronglyMeasurable).mp
  simp_rw [husimi_scaling]
  exact (hi.comp_smul spos.ne').const_mul _

private def absW (ψ : ℝ→ℂ) (u : Phase) := ‖WignerExtremizer.wigner ψ u.1 u.2‖

private theorem absW_at (ψ : ℝ→ℂ) (u : Phase) :
    absW ψ (s • u) = Real.pi⁻¹ * |(WignerHusimi.wigner (signal ψ) u.1 u.2).re| := by
  rcases u with ⟨a,k⟩
  change ‖WignerExtremizer.wigner ψ (s*a) (s*k)‖=_
  rw [wigner_scaling,norm_mul,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have eq : WignerHusimi.wigner (signal ψ) a k = ((WignerHusimi.wigner (signal ψ) a k).re:ℂ) := by
    apply Complex.ext
    · simp
    · simpa using WignerHusimi.wigner_im_zero (signal ψ) a k
  conv_lhs => rw [eq]
  simp [Real.norm_eq_abs,one_div]

theorem wigner_integral (ψ : ℝ→ℂ) :
    (∫ z : ℂ, |distribution (signal ψ) z|) = ∫ u : Phase, ‖WignerExtremizer.wigner ψ u.1 u.2‖ := by
  have changeCoord := Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun u : Phase => |(WignerHusimi.wigner (signal ψ) u.1 u.2).re|)
  change (∫ z : ℂ, |distribution (signal ψ) z|) = _ at changeCoord
  rw [changeCoord]
  have h := scaled_integral (absW ψ)
  simp_rw [absW_at] at h
  rw [integral_const_mul] at h
  exact mul_left_cancel₀ (inv_ne_zero Real.pi_ne_zero) h

/-- The actual physical Wigner distribution is absolutely integrable when
the square root of its physical Husimi distribution is integrable. -/
theorem wigner_integrable (ψ : ℝ→ℂ) (hf : MemLp ψ 2)
    (hi : Integrable (fun u : Phase => Real.sqrt (Q ψ u.1 u.2))) :
    Integrable (fun u : Phase => ‖WignerExtremizer.wigner ψ u.1 u.2‖) := by
  let f := signal ψ
  have h := (GagatsosGeneral.pure_first f (signal_memLp ψ hf) (amp_integrable ψ hf hi)).1.abs
  let g := fun u : Phase => |(WignerHusimi.wigner f u.1 u.2).re|
  have hg : Continuous g :=
    (Complex.continuous_re.comp (WignerL2Continuity.continuous_wigner f (signal_memLp ψ hf))).abs
  have hgi : Integrable g :=
    (Complex.volume_preserving_equiv_real_prod.integrable_comp hg.aestronglyMeasurable).mp h
  have hsI : Integrable (fun u : Phase => absW ψ (s • u)) := by
    simp_rw [absW_at]
    exact hgi.const_mul _
  have hinv := hsI.comp_smul (inv_ne_zero spos.ne')
  convert hinv using 1; funext u
  change absW ψ u = absW ψ (s • (s⁻¹ • u))
  rw [smul_smul,mul_inv_cancel₀ spos.ne',one_smul]

/-- The proposed coherent-state-normalized order-one-half Husimi area. -/
def area (ψ : ℝ→ℂ) := (∫ u : Phase, Real.sqrt (Q ψ u.1 u.2))^2/(8*Real.pi)

/-- For every L² wave function of finite physical Husimi square-root
integral, with the additive correction scaling by the physical mass. -/
theorem pure_affine (ψ : ℝ→ℂ) (hf : MemLp ψ 2)
    (hi : Integrable (fun u : Phase => Real.sqrt (Q ψ u.1 u.2))) :
    (∫ u : Phase, ‖WignerExtremizer.wigner ψ u.1 u.2‖) ≤ (4/Real.pi)*area ψ +
      (2*(2*Real.log 2-1)/Real.pi)*(∫ t : ℝ, ‖ψ t‖^2) := by
  have h := GagatsosGeneral.pure_affine (signal ψ) (signal_memLp ψ hf) (amp_integrable ψ hf hi)
  rw [wigner_integral,amplitude_integral,signal_mass,mul_pow,div_pow,Real.sq_sqrt (by positivity)] at h
  apply h.trans_eq
  unfold area
  field_simp
  ring

/-- The homogeneous form with a universal multiplier and physical
position–momentum phase-space measure. -/
theorem pure_universal (ψ : ℝ→ℂ) (hf : MemLp ψ 2)
    (hi : Integrable (fun u : Phase => Real.sqrt (Q ψ u.1 u.2))) :
    (∫ u : Phase, ‖WignerExtremizer.wigner ψ u.1 u.2‖) ≤
      (2*(1+2*Real.log 2)/Real.pi)*area ψ := by
  have h := GagatsosGeneral.pure_universal (signal ψ) (signal_memLp ψ hf) (amp_integrable ψ hf hi)
  rw [wigner_integral,amplitude_integral,mul_pow,div_pow,Real.sq_sqrt (by positivity)] at h
  apply h.trans_eq
  unfold area
  field_simp

/-- The affine bound for a unit-mass physical pure state. -/
theorem normalized_affine (ψ : ℝ→ℂ) (hf : MemLp ψ 2)
    (hi : Integrable (fun u : Phase => Real.sqrt (Q ψ u.1 u.2)))
    (h1 : (∫ t : ℝ, ‖ψ t‖^2)=1) :
    (∫ u : Phase, ‖WignerExtremizer.wigner ψ u.1 u.2‖) ≤
      (4/Real.pi)*area ψ+2*(2*Real.log 2-1)/Real.pi := by
  simpa only [h1,mul_one] using pure_affine ψ hf hi

#print axioms wigner_integrable
#print axioms pure_affine
#print axioms pure_universal
end GagatsosPhysical
