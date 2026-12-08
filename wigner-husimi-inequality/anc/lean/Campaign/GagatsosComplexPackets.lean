import Campaign.GagatsosCrossMoyal
import Campaign.GagatsosGaussianPackets

/-! Gaussian packets with any complex precision in the right half-plane.
The centered cross-Wigner mass and the Gaussian-window mass are controlled
by genuine zero-displacement overlaps. -/
noncomputable section
namespace GagatsosComplexPackets
open MeasureTheory Complex WignerPostselection
open scoped FourierTransform ComplexConjugate

def amplitude (A : ℂ) : ℝ := Real.sqrt (Real.sqrt (A.re/Real.pi))
def packet (A : ℂ) (x : ℝ) : ℂ := (amplitude A : ℂ)*Complex.exp (-A*(x:ℂ)^2/2)
def overlap (A B : ℂ) : ℂ := ∫ x : ℝ, packet A x * star (packet B x)
def zeta (A : ℂ) : ℂ := (1-A)/(1+A)

private theorem apos {A : ℂ} (h : 0<A.re) : 0<amplitude A := by unfold amplitude; positivity
private theorem asq {A : ℂ} (_h : 0<A.re) : (amplitude A)^2 = Real.sqrt (A.re/Real.pi) := by
  unfold amplitude; rw [Real.sq_sqrt (Real.sqrt_nonneg _)]

private lemma packet_even (A : ℂ) (x : ℝ) : packet A (-x)=packet A x := by simp [packet]

theorem packet_mass (A : ℂ) (hA : 0<A.re) : (∫ x : ℝ, ‖packet A x‖^2)=1 := by
  have eq (x : ℝ) : ‖packet A x‖^2=(amplitude A)^2*Real.exp (-A.re*x^2) := by
    simp only [packet,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,Complex.norm_exp,
      ←Real.exp_nat_mul,Complex.div_ofNat_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,
      ← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    congr 2; push_cast; ring
  simp_rw [eq]
  rw [integral_const_mul,integral_gaussian,asq hA,←Real.sqrt_mul (by positivity)]
  rw [show A.re/Real.pi*(Real.pi/A.re)=1 by field_simp,Real.sqrt_one]

theorem packet_memLp (A : ℂ) (hA : 0<A.re) : MemLp (packet A) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (by unfold packet; fun_prop)).mpr
  exact Integrable.of_integral_ne_zero ((packet_mass A hA).trans_ne one_ne_zero)

def prec (A B : ℂ) : ℂ := (A+conj B)/2
private lemma prec_pos {A B : ℂ} (hA : 0<A.re) (hB : 0<B.re) : 0<(prec A B).re := by
  simp [prec]; positivity

def quad (A B : ℂ) (q p : ℝ) : ℂ :=
  -(prec A B)*(q:ℂ)^2+(((conj B-A)*q)-2*Real.pi*I*p)^2/(4*prec A B)

/-- Actual centered cross-Wigner shape in Fourier frequency, including
complex phases and without a real-precision restriction. -/
theorem cross_value (A B : ℂ) (hA : 0<A.re) (hB : 0<B.re) (q p : ℝ) :
    WignerPostselection.cross (packet A) (packet B) q p =
      ((amplitude A*amplitude B:ℝ):ℂ)*((Real.pi:ℂ)/(prec A B))^(1/2:ℂ)*Complex.exp (quad A B q p) := by
  have hp := prec_pos hA hB
  rw [WignerPostselection.cross,Real.fourier_eq']
  let c := (conj B-A)*q-2*Real.pi*I*p
  have form (t : ℝ) : Complex.exp (((-2*Real.pi*inner ℝ t p:ℝ):ℂ)*I) •
      (packet A (q+t)*star (packet B (q-t))) =
      ((amplitude A*amplitude B:ℝ):ℂ)*Complex.exp (-(prec A B)*t^2+c*t-(prec A B)*q^2) := by
    have e : (((-2*Real.pi*inner ℝ t p:ℝ):ℂ)*I)+(-A*((q+t:ℝ):ℂ)^2/2)+(-(conj B)*((q-t:ℝ):ℂ)^2/2) =
        -(prec A B)*t^2+c*t-(prec A B)*q^2 := by
      simp only [RCLike.inner_apply,conj_trivial,prec,c]; push_cast; ring
    rw [←e,Complex.exp_add,Complex.exp_add]
    simp only [packet,smul_eq_mul,Complex.ofReal_mul,Complex.star_def,map_mul,Complex.conj_ofReal,←Complex.exp_conj,map_div₀,map_neg,map_pow]
    have two : conj (2:ℂ)=2 := by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
    rw [two]; ring
  simp_rw [form,sub_eq_add_neg]
  rw [integral_const_mul,integral_cexp_quadratic (b:=-prec A B) (by simpa using hp)]
  unfold quad; dsimp [c]; rw [neg_neg]; ring

private theorem overlap_value (A B : ℂ) (hA : 0<A.re) (hB : 0<B.re) :
    overlap A B = ((amplitude A*amplitude B:ℝ):ℂ)*((Real.pi:ℂ)/(prec A B))^(1/2:ℂ) := by
  rw [overlap,←GagatsosCrossMoyal.even_origin (packet A) (packet B) (packet_even B),cross_value A B hA hB]
  simp [quad]

/-- Exact squared fidelity of two normalized pure, centered Gaussian packets. -/
theorem overlap_sq (A B : ℂ) (hA : 0<A.re) (hB : 0<B.re) :
    ‖overlap A B‖^2 = 2*Real.sqrt A.re*Real.sqrt B.re/‖A+conj B‖ := by
  have hπ := Real.pi_pos
  have e (c : ℂ) : ‖c^(1/2:ℂ)‖^2=‖c‖ := by
    rw [show (1/2:ℂ)=↑(1/2:ℝ) by push_cast; rfl,Complex.norm_cpow_real,←Real.sqrt_eq_rpow,Real.sq_sqrt (norm_nonneg _)]
  rw [overlap_value A B hA hB,norm_mul,mul_pow,e,norm_div]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,abs_of_pos hπ]
  rw [mul_pow,asq hA,asq hB,
    Real.sqrt_div hA.le,Real.sqrt_div hB.le,prec,norm_div]
  norm_num
  have n : ‖A+conj B‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    intro hz
    have := congrArg Complex.re hz
    simp at this; linarith
  field_simp [Real.sqrt_ne_zero'.mpr hπ]
  nlinarith [Real.sq_sqrt hπ.le]

theorem overlap_ne_zero (A B : ℂ) (hA : 0<A.re) (hB : 0<B.re) : overlap A B ≠ 0 := by
  intro h
  have hp := prec_pos hA hB
  have H : A+conj B ≠ 0 := by intro e; simp [prec,e] at hp
  have s := overlap_sq A B hA hB
  rw [h,norm_zero,zero_pow (by decide : 2≠0)] at s
  exact (by positivity : 0<2*Real.sqrt A.re*Real.sqrt B.re/‖A+conj B‖).ne s

/-- Total variation of the genuine cross-Wigner kernel, using Moyal and
the homogeneity of its quadratic exponent. -/
theorem cross_mass (A B : ℂ) (hA : 0<A.re) (hB : 0<B.re) :
    (∫q:ℝ,∫p:ℝ,‖WignerPostselection.cross (packet A) (packet B) q p‖)=‖overlap A B‖⁻¹ := by
  let Q := fun q p : ℝ => -(quad A B q p).re
  have hom (q p : ℝ) : Q (Real.sqrt 2 • q) (Real.sqrt 2 • p)=2*Q q p := by
    have e : quad A B (Real.sqrt 2*q) (Real.sqrt 2*p) = (Real.sqrt 2:ℂ)^2*quad A B q p := by
      unfold quad; push_cast; ring
    have two : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    simp only [Q,smul_eq_mul,e,two,Complex.mul_re]; norm_num
  have shape (q p:ℝ) : ‖WignerPostselection.cross (packet A) (packet B) q p‖=
      ‖WignerPostselection.cross (packet A) (packet B) 0 0‖*Real.exp (-Q q p) := by
    rw [cross_value A B hA hB q p,cross_value A B hA hB 0 0,norm_mul,Complex.norm_exp]
    simp [quad,Q]
  have h := GagatsosCrossMoyal.gaussian_mass (packet A) (packet B) (by unfold packet; fun_prop)
    (by unfold packet; fun_prop) (packet_memLp A hA) (packet_memLp B hB) (packet_even B) Q hom shape
  rw [packet_mass A hA,packet_mass B hB,one_mul] at h
  exact (eq_inv_of_mul_eq_one_right h)

private theorem plus_ne {A B : ℂ} (hA : 0<A.re) (hB : 0<B.re) : A+conj B ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  simp at e; linarith

/-- Exact Cayley-disk form of the normalized overlap ratio, valid in the
entire right half-plane of complex precisions. -/
theorem siegel_overlap_ratio (A B : ℂ) (hA : 0<A.re) (hB : 0<B.re) :
    (‖overlap A 1‖*‖overlap B 1‖/‖overlap A B‖)^2=
    ‖1-conj (zeta A)*zeta B‖ := by
  have h1 : 0<(1:ℂ).re := by norm_num
  have a1 : (1:ℂ)+conj A≠0 := plus_ne h1 hA
  have b1 : (1:ℂ)+B≠0 := by simpa [add_comm] using plus_ne hB h1
  have ab := plus_ne hA hB
  have id : 1-conj (zeta A)*zeta B=2*(conj A+B)/((1+conj A)*(1+B)) := by
    simp only [zeta,map_div₀,map_sub,map_one,map_add]; field_simp; ring
  have nr : ‖conj A+B‖=‖A+conj B‖ := by simpa only [map_add,Complex.conj_conj] using Complex.norm_conj (A+conj B)
  have na : ‖1+conj A‖=‖A+1‖ := by simpa [add_comm] using Complex.norm_conj (A+1)
  rw [div_pow,mul_pow,overlap_sq A 1 hA h1,overlap_sq B 1 hB h1,overlap_sq A B hA hB,id,
    norm_div,norm_mul,norm_mul,nr,na,add_comm 1 B]
  norm_num
  have h := mul_pos (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hB)
  field_simp

/-- The actual normalized coherent amplitude, up to the irrelevant Weyl phase. -/
def coherent (A : ℂ) (q p : ℝ) : ℂ := (amplitude 1:ℂ)*GagatsosVacuumOne.overlap (packet A) q p

theorem coherent_cross (A : ℂ) (q p : ℝ) :
    ‖coherent A q p‖=‖WignerPostselection.cross (packet A) (packet 1) (q/2) (p/(2*Real.pi))‖ := by
  have e : WignerPostselection.cross (packet A) (packet 1) (q/2) (p/(2*Real.pi)) =
      Complex.exp (((p*q/2:ℝ):ℂ)*I)*coherent A q p := by
    rw [WignerPostselection.cross,Real.fourier_eq',coherent,GagatsosVacuumOne.overlap,← mul_assoc,←integral_const_mul]
    rw [←integral_add_left_eq_self (fun x : ℝ => (Complex.exp (((p*q/2:ℝ):ℂ)*I)*(amplitude 1:ℂ))*
      (packet A x*Complex.exp (-(x-q:ℂ)^2/2-I*p*x))) (q/2)]
    apply integral_congr_ae; filter_upwards with t
    have phase : -2*Real.pi*inner ℝ t (p/(2*Real.pi))= -p*t := by simp [RCLike.inner_apply]; field_simp
    rw [phase, smul_eq_mul]
    have two : conj (2:ℂ)=2 := by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
    have vac : star (packet 1 (q/2-t))=(amplitude 1:ℂ)*Complex.exp (-((q/2-t:ℝ):ℂ)^2/2) := by
      simp [packet,←Complex.exp_conj,two]
    rw [vac]
    let V := (amplitude 1:ℂ)*packet A (q/2+t)
    have e1 : (((-p*t:ℝ):ℂ)*I)-((q/2-t:ℝ):ℂ)^2/2 =
        (((p*q/2:ℝ):ℂ)*I)+(-(((q/2+t:ℝ):ℂ)-q)^2/2-I*p*((q/2+t:ℝ):ℂ)) := by push_cast; ring
    calc
      _ = V*Complex.exp ((((-p*t:ℝ):ℂ)*I)-((q/2-t:ℝ):ℂ)^2/2) := by
        rw [show (((-p*t:ℝ):ℂ)*I)-((q/2-t:ℝ):ℂ)^2/2 = (((-p*t:ℝ):ℂ)*I)+(-((q/2-t:ℝ):ℂ)^2/2) by ring,Complex.exp_add]; dsimp [V]; ring
      _ = _ := by rw [e1,Complex.exp_add]; dsimp [V]; ring
  rw [e,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

/-- Square root of the conjectural sharp Husimi right-hand side in physical
coordinates: the norm of the overlap with the standard vacuum determines it. -/
theorem coherent_mass (A : ℂ) (hA : 0<A.re) :
    (∫ q : ℝ, ∫ p : ℝ, ‖coherent A q p‖) = (4*Real.pi)/‖overlap A 1‖ := by
  let F := fun q p : ℝ => ‖WignerPostselection.cross (packet A) (packet 1) q p‖
  have pscale (q : ℝ) : (∫ p : ℝ, F (q/2) (p/(2*Real.pi))) = (2*Real.pi)*(∫ p : ℝ, F (q/2) p) := by
    simp_rw [div_eq_inv_mul,Measure.integral_comp_inv_mul_left]
    rw [abs_of_pos (by positivity),smul_eq_mul]
  have qscale : (∫ q:ℝ, ∫ p:ℝ, F (q/2) p) = 2*(∫q:ℝ,∫p:ℝ,F q p) := by
    simp_rw [div_eq_inv_mul]
    simpa using Measure.integral_comp_inv_mul_left (fun q:ℝ => ∫p:ℝ,F q p) 2
  simp_rw [coherent_cross]
  change (∫ q:ℝ,∫p:ℝ,F (q/2) (p/(2*Real.pi))) = _
  simp_rw [pscale,integral_const_mul,qscale,F,cross_mass A 1 hA (by norm_num)]
  ring

end GagatsosComplexPackets

