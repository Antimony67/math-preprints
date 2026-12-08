import Campaign.GagatsosVacuumOne
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Normalized real Gaussian packets and their genuine one-mode physical
cross-Wigner and Husimi integrals, with Planck's constant equal to one. -/
noncomputable section
namespace GagatsosGaussianPackets
open MeasureTheory Complex WignerExtremizer GagatsosVacuumOne
open scoped ComplexConjugate

def amplitude (s : ℝ) : ℝ := (Real.sqrt (s*Real.sqrt Real.pi))⁻¹
def packet (s x : ℝ) : ℂ := ((amplitude s*Real.exp (-(x^2)/(2*s^2)):ℝ):ℂ)
def width (s : ℝ) : ℝ := (s^2+(s⁻¹)^2)/2
def chirp (s : ℝ) : ℝ := ((s⁻¹)^2-s^2)/width s
def envelope (s q p : ℝ) : ℝ := Real.exp (-(q^2+p^2)/width s)/(Real.pi*Real.sqrt (width s))

def cross (f g : ℝ → ℂ) (q p : ℝ) : ℂ := (1/(Real.pi:ℂ))*∫ t : ℝ,
  f (q+t)*star (g (q-t))*Complex.exp (((-2*p*t:ℝ):ℂ)*I)

@[simp] theorem cross_self (f : ℝ→ℂ) (q p : ℝ) : cross f f q p = wigner f q p := rfl

theorem width_pos (s : ℝ) (hs : 0<s) : 0<width s := by unfold width; positivity

private theorem quadratic_integral (b : ℝ) (hb : 0<b) (c d : ℂ) :
    (∫ x : ℝ, Complex.exp (-(b:ℂ)*x^2+c*x+d)) =
    (Real.sqrt (Real.pi/b):ℂ)*Complex.exp (d+c^2/(4*b)) := by
  rw [integral_cexp_quadratic (b:=-(b:ℂ)) (by simp [hb])]
  simp only [neg_neg]
  have e := Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hb.le) (1/2:ℝ)
  rw [← Real.sqrt_eq_rpow] at e
  push_cast at e
  rw [←e]
  congr 2
  ring

private theorem general_cross (s t : ℝ) (hs : 0<s) (ht : 0<t) (q p : ℝ) :
    let A := (1/s^2+1/t^2)/2
    let C := (((1/t^2-1/s^2)*q:ℝ):ℂ)-2*I*p
    cross (packet s) (packet t) q p = ((amplitude s*amplitude t*Real.sqrt (Real.pi/A)/Real.pi:ℝ):ℂ)*
      Complex.exp ((-A*q^2:ℝ)+C^2/(4*A)) := by
  intro A C
  have hA : 0<A := by dsimp [A]; positivity
  have eq (x : ℝ) : packet s (q+x)*star (packet t (q-x))*Complex.exp (((-2*p*x:ℝ):ℂ)*I) =
      ((amplitude s*amplitude t:ℝ):ℂ)*Complex.exp (-(A:ℂ)*x^2+C*x+((-A*q^2:ℝ):ℂ)) := by
    have ex : ((-(q+x)^2/(2*s^2):ℝ):ℂ)+((-(q-x)^2/(2*t^2):ℝ):ℂ)+((-2*p*x:ℝ):ℂ)*I =
        -(A:ℂ)*x^2+C*x+((-A*q^2:ℝ):ℂ) := by
      dsimp [A,C]; push_cast; ring
    rw [←ex,Complex.exp_add,Complex.exp_add]
    simp only [packet,Complex.ofReal_mul,Complex.ofReal_exp,Complex.star_def,map_mul,←Complex.exp_conj,Complex.conj_ofReal]
    ring
  unfold cross
  simp_rw [eq]
  rw [integral_const_mul,quadratic_integral _ hA]
  push_cast
  ring

private lemma amp_prod (s : ℝ) (hs : 0<s) : amplitude s*amplitude s⁻¹=(Real.sqrt Real.pi)⁻¹ := by
  unfold amplitude
  rw [←mul_inv,←Real.sqrt_mul (by positivity)]
  congr 2
  rw [show s*Real.sqrt Real.pi*(s⁻¹*Real.sqrt Real.pi)=Real.pi by
    rw [show s*Real.sqrt Real.pi*(s⁻¹*Real.sqrt Real.pi)=(s*s⁻¹)*(Real.sqrt Real.pi)^2 by ring,
      mul_inv_cancel₀ hs.ne',one_mul,Real.sq_sqrt Real.pi_pos.le]]

private theorem reciprocal_exp (s q p : ℝ) (hs : 0<s) :
    ((-width s*q^2:ℝ):ℂ)+((((s^2-(s⁻¹)^2)*q:ℝ):ℂ)-2*I*p)^2/(4*width s) =
      ((-(q^2+p^2)/width s:ℝ):ℂ)+((chirp s*q*p:ℝ):ℂ)*I := by
  unfold chirp width
  push_cast
  have sn : (s:ℂ)≠0 := by exact_mod_cast hs.ne'
  have wn : ((s:ℂ)^2+((s:ℂ)⁻¹)^2) ≠ 0 := by exact_mod_cast (show s^2+(s⁻¹)^2≠0 by positivity)
  have wn4 : 1+(s:ℂ)^4≠0 := by exact_mod_cast (show 1+s^4≠0 by positivity)
  field_simp [sn,wn,wn4]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Exact complex interference kernel for two centered, reciprocally squeezed
packets. Its phase is a bilinear chirp, and its envelope is a radial Gaussian. -/
theorem cross_reciprocal (s : ℝ) (hs : 0<s) (q p : ℝ) :
    cross (packet s) (packet s⁻¹) q p = (envelope s q p:ℂ)*Complex.exp (((chirp s*q*p:ℝ):ℂ)*I) := by
  have e := general_cross s s⁻¹ hs (inv_pos.mpr hs) q p
  dsimp only at e
  rw [show (1/s^2+1/(s⁻¹)^2)/2=width s by simp [width, one_div,inv_pow,add_comm],
    show 1/(s⁻¹)^2-1/s^2=s^2-(s⁻¹)^2 by simp [one_div,inv_pow],amp_prod s hs,
    reciprocal_exp s q p hs,Complex.exp_add] at e
  rw [e,←mul_assoc]
  unfold envelope
  rw [Real.sqrt_div Real.pi_pos.le]
  simp only [←Complex.ofReal_exp,←Complex.ofReal_mul]
  congr 2
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]

private lemma amp_pos (s : ℝ) (hs : 0<s) : 0<amplitude s := by unfold amplitude; positivity

private lemma amp_sq (s : ℝ) (hs : 0<s) : (amplitude s)^2=(s*Real.sqrt Real.pi)⁻¹ := by
  rw [amplitude,inv_pow,Real.sq_sqrt (by positivity)]

private theorem plane_integral (a b : ℝ) (_ha : 0<a) (_hb : 0<b) :
    (∫ z : ℝ × ℝ, Real.exp (-(a*z.1^2+b*z.2^2))) = Real.sqrt (Real.pi/a)*Real.sqrt (Real.pi/b) := by
  simp_rw [neg_add_rev,← neg_mul,Real.exp_add]
  rw [show (∫ z : ℝ × ℝ, Real.exp (-b*z.2^2)*Real.exp (-a*z.1^2)) =
    ∫ z : ℝ × ℝ, Real.exp (-a*z.1^2)*Real.exp (-b*z.2^2) by simp_rw [mul_comm (Real.exp (-b*_))]]
  exact (integral_prod_mul (μ:=volume) (ν:=volume) (fun x : ℝ => Real.exp (-a*x^2))
    (fun y : ℝ => Real.exp (-b*y^2))).trans (by rw [integral_gaussian,integral_gaussian])

/-- Each physical packet has unit L² mass. -/
theorem packet_mass (s : ℝ) (hs : 0<s) : (∫ x : ℝ, ‖packet s x‖^2)=1 := by
  have e (x : ℝ) : ‖packet s x‖^2=(amplitude s)^2*Real.exp (-s⁻¹^2*x^2) := by
    simp only [packet,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,←Real.exp_nat_mul]
    congr 2; push_cast; ring
  simp_rw [e]
  rw [integral_const_mul,integral_gaussian,amp_sq s hs]
  rw [show Real.pi/((s⁻¹)^2)=s^2*Real.pi by field_simp,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le,inv_mul_cancel₀ (by positivity)]

theorem packet_memLp (s : ℝ) (hs : 0<s) : MemLp (packet s) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (by unfold packet; fun_prop)).mpr
  exact Integrable.of_integral_ne_zero (by rw [packet_mass s hs]; norm_num)

/-- Physical Wigner density of one normalized squeezed packet. -/
theorem wigner_packet (s : ℝ) (hs : 0<s) (q p : ℝ) :
    wigner (packet s) q p = ((Real.exp (-(q^2/s^2+s^2*p^2))/Real.pi:ℝ):ℂ) := by
  have h := general_cross s s hs hs q p
  dsimp only at h
  rw [show (1/s^2+1/s^2)/2=1/s^2 by ring,sub_self,zero_mul,Complex.ofReal_zero,zero_sub] at h
  have e : (((-(1/s^2)*q^2:ℝ):ℂ) + (-(2*I*p))^2/(4*((1/s^2:ℝ):ℂ))) =
      ((-(q^2/s^2+s^2*p^2):ℝ):ℂ) := by
    push_cast
    have sn : (s:ℂ)≠0 := by exact_mod_cast hs.ne'
    field_simp [sn]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [e,←Complex.ofReal_exp,←sq,amp_sq s hs,show Real.pi/(1/s^2)=s^2*Real.pi by field_simp,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le,inv_mul_cancel₀ (by positivity),←Complex.ofReal_mul] at h
  exact h.trans (by congr 1; ring)

/-- Lebesgue L¹ mass of the actual physical Wigner function. -/
theorem wigner_mass (s : ℝ) (hs : 0<s) : (∫ z : ℝ × ℝ, ‖wigner (packet s) z.1 z.2‖)=1 := by
  simp_rw [wigner_packet s hs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos (Real.exp_pos _) Real.pi_pos)]
  rw [integral_div]
  simp_rw [show ∀ q : ℝ, q^2/s^2=(s⁻¹)^2*q^2 from fun q => by ring]
  rw [plane_integral _ _ (by positivity) (sq_pos_of_pos hs), ←Real.sqrt_mul (by positivity),
    show (Real.pi/s⁻¹^2)*(Real.pi/s^2)=Real.pi^2 by field_simp,
    Real.sqrt_sq Real.pi_pos.le,div_self Real.pi_ne_zero]

@[simp] theorem envelope_pos (s : ℝ) (hs : 0<s) (q p : ℝ) : 0<envelope s q p := by
  unfold envelope; exact div_pos (Real.exp_pos _) (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (width_pos s hs)))

/-- Total variation of the oscillatory reciprocal-packet cross kernel. -/
theorem envelope_mass (s : ℝ) (hs : 0<s) : (∫ z : ℝ × ℝ, envelope s z.1 z.2)=Real.sqrt (width s) := by
  have hw := width_pos s hs
  have eq (z : ℝ × ℝ) : -(z.1^2+z.2^2)/width s = -((width s)⁻¹*z.1^2+(width s)⁻¹*z.2^2) := by ring
  simp only [envelope,eq,integral_div]
  rw [plane_integral _ _ (inv_pos.mpr hw) (inv_pos.mpr hw),←sq,Real.sq_sqrt (by positivity)]
  apply (div_eq_iff (by positivity)).mpr
  rw [div_inv_eq_mul,show Real.sqrt (width s)*(Real.pi*Real.sqrt (width s)) = Real.pi*(Real.sqrt (width s))^2 by ring,
    Real.sq_sqrt hw.le]

/-- Absolute convergence of each separated one-mode Wigner integrand. -/
theorem cross_kernel_integrable (s t : ℝ) (hs : 0<s) (ht : 0<t) (q p : ℝ) :
    Integrable (fun x : ℝ => packet s (q+x)*star (packet t (q-x))*Complex.exp (((-2*p*x:ℝ):ℂ)*I)) := by
  have i := ((packet_memLp s hs).comp_measurePreserving (measurePreserving_add_left volume q)).integrable_mul
    (((packet_memLp t ht).comp_measurePreserving (volume.measurePreserving_sub_left q)).star)
  apply i.norm.mono' (by unfold packet; fun_prop)
  filter_upwards with x
  change ‖packet s (q+x)*star (packet t (q-x))*_‖ ≤ ‖packet s (q+x)*star (packet t (q-x))‖
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

/-- Exchanging the two vectors conjugates the genuine physical cross kernel. -/
theorem cross_swap (f g : ℝ→ℂ) (q p : ℝ) : cross g f q p = conj (cross f g q p) := by
  simp only [cross,map_mul,map_div₀,map_one,Complex.conj_ofReal]
  congr 1
  rw [←integral_conj,←integral_neg_eq_self (fun t : ℝ => g (q+t)*star (f (q-t))*Complex.exp (((-2*p*t:ℝ):ℂ)*I))]
  apply integral_congr_ae
  filter_upwards with t
  simp [sub_eq_add_neg,←Complex.exp_conj,mul_comm]
  have two : (starRingEnd ℂ) (2:ℂ) = 2 := by
    rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
  simp [two]

/-- Complete square for the project's physical coherent-window overlap. -/
private theorem gaussian_overlap (s : ℝ) (hs : 0<s) (q p : ℝ) :
    let A := (1+s⁻¹^2)/2
    overlap (packet s) q p = (((amplitude s)*Real.sqrt (Real.pi/A):ℝ):ℂ)*
       Complex.exp (-(q:ℂ)^2/2+((q:ℂ)-I*p)^2/(4*A)) := by
  intro A
  have ha : 0<A := by dsimp [A]; positivity
  have form (x : ℝ) : packet s x*Complex.exp (-(x-q:ℂ)^2/2-I*p*x) =
      (amplitude s:ℂ)*Complex.exp (-(A:ℂ)*x^2+((q:ℂ)-I*p)*x-(q:ℂ)^2/2) := by
    simp only [packet,Complex.ofReal_mul,Complex.ofReal_exp,mul_assoc,←Complex.exp_add]
    congr 2
    dsimp [A]; push_cast; ring
  unfold overlap
  simp_rw [form,sub_eq_add_neg]
  rw [integral_const_mul,quadratic_integral _ ha]
  push_cast
  ring

theorem overlap_kernel_integrable (s : ℝ) (hs : 0<s) (q p : ℝ) :
    Integrable (fun x : ℝ => packet s x*Complex.exp (-(x-q:ℂ)^2/2-I*p*x)) := by
  apply Integrable.of_integral_ne_zero
  change overlap (packet s) q p ≠ 0
  rw [gaussian_overlap s hs]
  apply mul_ne_zero _ (Complex.exp_ne_zero _)
  apply Complex.ofReal_ne_zero.mpr
  exact (mul_pos (amp_pos s hs) (Real.sqrt_pos.mpr (by positivity))).ne'

/-- The square root of the physical Husimi density of a squeezed vacuum. -/
theorem husimi_root (s : ℝ) (hs : 0<s) (q p : ℝ) :
    Real.sqrt (Q (packet s) q p) = Real.sqrt (s/(Real.pi*(1+s^2)))*
      Real.exp (-(q^2+s^2*p^2)/(2*(1+s^2))) := by
  let A := (1+s⁻¹^2)/2
  have ha : 0<A := by dsimp [A]; positivity
  have re : (-(q:ℂ)^2/2+((q:ℂ)-I*p)^2/(4*A)).re = -(q^2+s^2*p^2)/(2*(1+s^2)) := by
    rw [show (4:ℂ)*A=↑(4*A:ℝ) by push_cast; rfl,show (2:ℂ)=↑(2:ℝ) by norm_num]
    simp only [Complex.add_re,Complex.div_ofReal_re,Complex.neg_re,Complex.sub_re,Complex.ofReal_re,
      pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.sub_im]
    dsimp [A]; field_simp; ring
  have fac : (amplitude s*Real.sqrt (Real.pi/A))/Real.sqrt (2*Real.pi*Real.sqrt Real.pi) =
      Real.sqrt (s/(Real.pi*(1+s^2))) := by
    have hπ := Real.pi_pos
    apply (sq_eq_sq₀ (div_nonneg (mul_nonneg (amp_pos s hs).le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),amp_sq s hs,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    dsimp [A]; field_simp [Real.sqrt_ne_zero'.mpr hπ]
    nlinarith [Real.sq_sqrt hπ.le]
  unfold Q
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),gaussian_overlap s hs]
  change ‖(↑(amplitude s*Real.sqrt (Real.pi/A)):ℂ)* Complex.exp _‖/_= _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (amp_pos s hs).le (Real.sqrt_nonneg _)),Complex.norm_exp,re,←fac]
  ring

/-- Integral of the square root of the physical Husimi density on the plane. -/
theorem husimi_mass (s : ℝ) (hs : 0<s) :
    (∫ z : ℝ × ℝ, Real.sqrt (Q (packet s) z.1 z.2))=2*Real.sqrt (Real.pi*(s+s⁻¹)) := by
  let a := 1/(2*(1+s^2))
  let b := s^2/(2*(1+s^2))
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  have e (q p : ℝ) : -(q^2+s^2*p^2)/(2*(1+s^2))=-(a*q^2+b*p^2) := by dsimp [a,b]; ring
  simp_rw [husimi_root s hs,e]
  rw [integral_const_mul,plane_integral a b ha hb]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  dsimp [a,b]; field_simp; ring

end GagatsosGaussianPackets


