import Campaign.WignerRiceComparison
import Campaign.WignerAffineMode

/-! The sharp Gagatsos Wigner/Husimi inequality on the entire vacuum–single
photon subspace, for pure signals. Position and momentum use ℏ = 1. -/
noncomputable section
namespace GagatsosVacuumOne
open MeasureTheory Complex Polynomial WignerAffineMode WignerExtremizer WignerSlicePolynomial
open WignerRiceMixture

/-- The unnormalized physical Gaussian-window overlap. The coherent state's
global phase disappears from the Husimi density. -/
def overlap (f : ℝ→ℂ) (q p : ℝ) : ℂ :=
  ∫ t : ℝ, f t * Complex.exp (-(t-q:ℂ)^2/2-I*p*t)

/-- The physical Husimi density per unit position–momentum area. -/
def Q (f : ℝ→ℂ) (q p : ℝ) : ℝ :=
  ‖overlap f q p‖^2/(2*Real.pi*Real.sqrt Real.pi)

private theorem tilt_affine (a b z : ℂ) :
    (∫ t : ℝ, Complex.exp (-(t:ℂ)^2) * ((a+b*t)*Complex.exp (z*t))) =
      (Real.sqrt Real.pi:ℂ) * ((a+b*(z/2))*Complex.exp (z^2/4)) := by
  let P : ℂ[X] := C a+C b*X
  have val : (momentTransform P).eval z = a+b*(z/2) := by
    by_cases hb : b=0
    · subst b; simp [P,momentTransform,momentPolynomial]
    · have deg : P.natDegree=1 := by rw [show P=C b*X+C a by dsimp [P]; abel,natDegree_linear hb]
      rw [momentTransform,deg]
      simp [Finset.sum_range_succ,momentPolynomial,P,hb]; ring_nf
  have h := momentTransform_eval P z
  rw [gaussian_convert,val] at h
  simpa only [P,eval_add,eval_C,eval_mul,eval_X] using
    (inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne' :
      (Real.sqrt Real.pi:ℂ)≠0)).mp h

private theorem overlap_norm (a b : ℂ) (q p : ℝ) :
    ‖overlap (affineState a b) q p‖ =
      Real.sqrt Real.pi * Real.exp (-(q^2+p^2)/4) * ‖a+b*((q:ℂ)-I*p)/2‖ := by
  let z := (q:ℂ)-I*p
  have eq : overlap (affineState a b) q p =
      Complex.exp (-(q:ℂ)^2/2) * ∫ t : ℝ, Complex.exp (-(t:ℂ)^2)*((a+b*t)*Complex.exp (z*t)) := by
    rw [overlap,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    simp only [affineState,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,
      Complex.ofReal_pow,Complex.ofReal_ofNat]
    calc
      _ = (a+b*t) * Complex.exp (-(t:ℂ)^2/2 + (-(t-q:ℂ)^2/2-I*p*t)) := by rw [Complex.exp_add]; ring
      _ = (a+b*t) * Complex.exp (-(q:ℂ)^2/2 + (-(t:ℂ)^2+z*t)) := by dsimp [z]; ring_nf
      _ = _ := by rw [Complex.exp_add,Complex.exp_add]; ring
  rw [eq,tilt_affine a b z]
  simp only [norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have e : (-(q:ℂ)^2/2).re+(z^2/4).re = -(q^2+p^2)/4 := by
    dsimp only [z]; simp [pow_two,Complex.div_ofNat_re,Complex.mul_re,Complex.mul_im]; ring
  rw [←e,Real.exp_add]
  dsimp only [z]
  rw [show b*(((q:ℂ)-I*p)/2)=b*((q:ℂ)-I*p)/2 by ring]
  ring

private theorem translate (a : ℂ) (h : ℝ→ℝ) :
    (∫ z : ℂ, Real.exp (-‖z‖^2)*h (‖z+a‖^2)) = Real.pi*gaussian a h := by
  rw [←integral_sub_right_eq_self (fun z : ℂ => Real.exp (-‖z‖^2)*h (‖z+a‖^2)) a]
  simp only [sub_add_cancel]
  rw [gaussian,mul_div_cancel₀ _ Real.pi_ne_zero]
  apply integral_congr_ae; filter_upwards with z; exact mul_comm _ _

private theorem radial_affine (a b : ℂ) (hb : b≠0) :
    Real.pi*(∫ z : ℂ, Real.exp (-‖z‖^2)*|‖a+b*z‖^2-‖b‖^2/2|) <
      (∫ z : ℂ, Real.exp (-‖z‖^2)*‖a+b*z‖)^2 := by
  let c := a/b
  have norm (z : ℂ) : ‖a+b*z‖ = ‖b‖*‖z+c‖ := by
    rw [←norm_mul]
    congr 1; dsimp only [c]; field_simp; ring
  have w (z : ℂ) : Real.exp (-‖z‖^2)*|‖a+b*z‖^2-‖b‖^2/2| =
      (‖b‖^2/2)*(Real.exp (-‖z‖^2)*|2*‖z+c‖^2-1|) := by
    rw [norm,mul_pow,show ‖b‖^2*‖z+c‖^2-‖b‖^2/2 = (‖b‖^2/2)*(2*‖z+c‖^2-1) by ring,
      abs_mul,abs_of_nonneg (by positivity : 0≤‖b‖^2/2)]
    ring
  have v (z : ℂ) : Real.exp (-‖z‖^2)*‖a+b*z‖ =
      (‖b‖/Real.sqrt 2)*(Real.exp (-‖z‖^2)*Real.sqrt (2*‖z+c‖^2)) := by
    rw [norm,Real.sqrt_mul (by norm_num),Real.sqrt_sq (norm_nonneg _)]
    field_simp
  simp_rw [w,v]
  rw [integral_const_mul,integral_const_mul,translate c (fun s => |2*s-1|),translate c (fun s => Real.sqrt (2*s))]
  have hr := WignerRiceComparison.rice_strict c
  rw [mul_pow,mul_pow,div_pow,Real.sq_sqrt (by norm_num)]
  have t := mul_lt_mul_of_pos_left hr (by positivity : 0<‖b‖^2/2*Real.pi^2)
  linarith only [t]



private theorem phase_integral (f : ℝ→ℝ→ℝ) :
    (∫ z : ℝ×ℝ, f z.1 z.2) = ∫ z : ℂ, f z.re (-z.im) := by
  let F := fun z : ℂ => f z.re z.im
  calc
    _ = ∫ z : ℂ, F z := (Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding (fun z : ℝ×ℝ => f z.1 z.2)).symm
    _ = ∫ z : ℂ, F (Complex.conjLIE z) :=
      (Complex.conjLIE.measurePreserving.integral_comp
        Complex.conjLIE.toHomeomorph.measurableEmbedding F).symm
    _ = _ := by simp only [F,Complex.conjLIE_apply,Complex.conj_re,Complex.conj_im]

private theorem wigner_l1 (a b : ℂ) :
    (∫ z : ℝ×ℝ, ‖wigner (affineState a b) z.1 z.2‖) =
      (1/Real.sqrt Real.pi)*(∫ z : ℂ,Real.exp (-‖z‖^2)*|‖a+b*z‖^2-‖b‖^2/2|) := by
  rw [phase_integral (fun q p => ‖wigner (affineState a b) q p‖),←integral_const_mul]
  apply integral_congr_ae; filter_upwards with z
  rw [wigner_affine,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity)]
  have h : (z.re:ℂ) - ↑(-z.im)*I = z := by push_cast; simp
  rw [h,neg_sq,Complex.sq_norm z,Complex.normSq_apply]
  simp only [sq]; ring

private theorem husimi_sqrt_integral (a b : ℂ) :
    (∫ z : ℝ×ℝ, Real.sqrt (Q (affineState a b) z.1 z.2)) =
      (4*Real.sqrt Real.pi/Real.sqrt (2*Real.pi*Real.sqrt Real.pi)) *
        (∫ z : ℂ, Real.exp (-‖z‖^2)*‖a+b*z‖) := by
  rw [phase_integral (fun q p => Real.sqrt (Q (affineState a b) q p))]
  let K := fun z : ℂ => Real.sqrt (Q (affineState a b) z.re (-z.im))
  have val (z : ℂ) : K ((2:ℝ) • z) =
      (Real.sqrt Real.pi/Real.sqrt (2*Real.pi*Real.sqrt Real.pi))*(Real.exp (-‖z‖^2)*‖a+b*z‖) := by
    dsimp only [K,Q]
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),overlap_norm]
    have re2 : ((2:ℝ) • z).re=2*z.re := by simp
    have im2 : ((2:ℝ) • z).im=2*z.im := by simp
    rw [re2,im2]
    push_cast
    have e : a+b*(2*(z.re:ℂ)-I * -(2*(z.im:ℂ)))/2 = a+b*z := by
      calc
        _ = a+b*((z.re:ℂ)+(z.im:ℂ)*I) := by ring
        _ = _ := by rw [Complex.re_add_im]
    have ex : -((2*z.re)^2+(-(2*z.im))^2)/4 = -‖z‖^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]; ring
    rw [e,ex]; ring
  have scale := Measure.integral_comp_smul_of_nonneg volume K 2 (hR:=by norm_num)
  simp_rw [val] at scale
  rw [integral_const_mul,Complex.finrank_real_complex,smul_eq_mul] at scale
  change (∫ z, K z) = _
  linear_combination -4*scale

private theorem physical_scale (H : ℝ) :
    (4*Real.sqrt Real.pi/Real.sqrt (2*Real.pi*Real.sqrt Real.pi)*H)^2/(8*Real.pi) =
      H^2/(Real.pi*Real.sqrt Real.pi) := by
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le,Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- At ℏ=1 every pure state in the span of the vacuum and first photon,
with a nonzero first-photon amplitude, obeys the sharp Gagatsos inequality
strictly. Both sides use the actual midpoint Wigner integral and the
actual normalized Gaussian coherent-state Husimi density. -/
theorem strict (a b : ℂ) (hb : b≠0) :
    (∫ z : ℝ×ℝ, ‖wigner (affineState a b) z.1 z.2‖) <
      (∫ z : ℝ×ℝ, Real.sqrt (Q (affineState a b) z.1 z.2))^2/(8*Real.pi) := by
  rw [wigner_l1,husimi_sqrt_integral]
  let W := ∫ z : ℂ,Real.exp (-‖z‖^2)*|‖a+b*z‖^2-‖b‖^2/2|
  let H := ∫ z : ℂ,Real.exp (-‖z‖^2)*‖a+b*z‖
  have r : Real.pi*W<H^2 := radial_affine a b hb
  have hs := Real.sqrt_pos.mpr Real.pi_pos
  change (1/Real.sqrt Real.pi)*W < (4*Real.sqrt Real.pi/Real.sqrt (2*Real.pi*Real.sqrt Real.pi)*H)^2/(8*Real.pi)
  calc
    _ = (Real.pi*W)/(Real.pi*Real.sqrt Real.pi) := by field_simp
    _ < H^2/(Real.pi*Real.sqrt Real.pi) := (div_lt_div_iff_of_pos_right (by positivity)).mpr r
    _ = _ := (physical_scale H).symm

/-- Vacuum multiples attain the coherent-state value, including the zero
signal under the homogeneous normalization. -/
theorem vacuum (a : ℂ) :
    (∫ z : ℝ×ℝ, ‖wigner (affineState a 0) z.1 z.2‖) =
      (∫ z : ℝ×ℝ, Real.sqrt (Q (affineState a 0) z.1 z.2))^2/(8*Real.pi) := by
  have e : (∫ z : ℂ,Real.exp (-‖z‖^2))=Real.pi := by
    have h := Complex.integral_exp_neg_rpow (p:=2) (by norm_num)
    norm_num [Real.rpow_two,Real.Gamma_add_one,Real.Gamma_one] at h
    exact h
  rw [wigner_l1,husimi_sqrt_integral,physical_scale]
  simp only [zero_mul,add_zero,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_div,sub_zero,
    abs_of_nonneg (sq_nonneg ‖a‖),integral_mul_const,e]
  field_simp

/-- All unnormalized affine-Gaussian signals satisfy the inequality, and
among them equality holds exactly for vacuum multiples. -/
theorem sharp (a b : ℂ) :
    (∫ z : ℝ×ℝ, ‖wigner (affineState a b) z.1 z.2‖) ≤
      (∫ z : ℝ×ℝ, Real.sqrt (Q (affineState a b) z.1 z.2))^2/(8*Real.pi) ∧
    ((∫ z : ℝ×ℝ, ‖wigner (affineState a b) z.1 z.2‖) =
      (∫ z : ℝ×ℝ, Real.sqrt (Q (affineState a b) z.1 z.2))^2/(8*Real.pi) ↔ b=0) := by
  by_cases h : b=0
  · subst b; exact ⟨(vacuum a).le,⟨fun _ => rfl,fun _ => vacuum a⟩⟩
  · exact ⟨(strict a b h).le,⟨fun e => ((strict a b h).ne e).elim,fun e => (h e).elim⟩⟩

#print axioms strict
#print axioms sharp
end GagatsosVacuumOne
