import Campaign.GagatsosVacuumOne
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FunProp

/-! The physical d-mode Wigner and Husimi integrals, ordered by mode.
At d=1 the lag and the Gaussian window are those of the one-mode
physical definitions. The tensor identities below are the finite-product
Fubini theorem applied to these integrals. -/
noncomputable section
namespace GagatsosProductPhase
open MeasureTheory Complex
open scoped ComplexConjugate

abbrev Position (d : ℕ) := Fin d → ℝ
abbrev Phase (d : ℕ) := Fin d → ℝ × ℝ

def productState (d : ℕ) (f : ℝ→ℂ) (x : Position d) := ∏ i, f (x i)
def lagKernel (f g : ℝ→ℂ) (z : ℝ×ℝ) (y : ℝ) :=
  f (z.1+y)*star (g (z.1-y))*exp (((-2*z.2*y:ℝ):ℂ)*I)
def probeKernel (f : ℝ→ℂ) (z : ℝ×ℝ) (y : ℝ) :=
  f y * exp (-(y-z.1:ℂ)^2/2-I*z.2*y)

def lag {d : ℕ} (f g : Position d → ℂ) (z : Phase d) (y : Position d) :=
  f (fun i => (z i).1+y i)*star (g (fun i => (z i).1-y i))*
    ∏ i, exp (((-2*(z i).2*y i:ℝ):ℂ)*I)
def window {d : ℕ} (f : Position d → ℂ) (z : Phase d) (y : Position d) :=
  f y * ∏ i, exp (-(y i-(z i).1:ℂ)^2/2-I*(z i).2*y i)

def cross {d : ℕ} (f g : Position d → ℂ) (z : Phase d) :=
  ((1:ℂ)/Real.pi)^d * ∫ y, lag f g z y
def wigner {d : ℕ} (f : Position d → ℂ) (z : Phase d) := cross f f z
def coherent {d : ℕ} (f : Position d → ℂ) (z : Phase d) :=
  ((Real.sqrt (2*Real.pi*Real.sqrt Real.pi):ℂ)⁻¹)^d * ∫ y, window f z y
def Q {d : ℕ} (f : Position d → ℂ) (z : Phase d) := ‖coherent f z‖^2
def area {d : ℕ} (f : Position d → ℂ) := (∫ z, Real.sqrt (Q f z))^2/(8*Real.pi)^d

def oneCross (f g : ℝ→ℂ) (z : ℝ×ℝ) := (1/(Real.pi:ℂ))*∫ y, lagKernel f g z y
def oneCoherent (f : ℝ→ℂ) (z : ℝ×ℝ) :=
  (Real.sqrt (2*Real.pi*Real.sqrt Real.pi):ℂ)⁻¹*GagatsosVacuumOne.overlap f z.1 z.2

theorem norm_oneCoherent (f : ℝ→ℂ) (z : ℝ×ℝ) :
    ‖oneCoherent f z‖ = Real.sqrt (GagatsosVacuumOne.Q f z.1 z.2) := by
  unfold oneCoherent GagatsosVacuumOne.Q
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  ring

theorem lag_product (d : ℕ) (f g : ℝ→ℂ) (z : Phase d) (y : Position d) :
    lag (productState d f) (productState d g) z y = ∏ i, lagKernel f g (z i) (y i) := by
  simp only [lag,productState,lagKernel,Complex.star_def,map_prod,Finset.prod_mul_distrib]

theorem window_product (d : ℕ) (f : ℝ→ℂ) (z : Phase d) (y : Position d) :
    window (productState d f) z y = ∏ i, probeKernel f (z i) (y i) := by
  simp only [window,productState,probeKernel,Finset.prod_mul_distrib]

theorem cross_product (d : ℕ) (f g : ℝ→ℂ) (z : Phase d) :
    cross (productState d f) (productState d g) z = ∏ i, oneCross f g (z i) := by
  unfold cross oneCross
  simp_rw [lag_product]
  rw [integral_fin_nat_prod_volume_eq_prod (fun i => lagKernel f g (z i)),Finset.prod_mul_distrib]
  simp

theorem coherent_product (d : ℕ) (f : ℝ→ℂ) (z : Phase d) :
    coherent (productState d f) z = ∏ i, oneCoherent f (z i) := by
  unfold coherent oneCoherent GagatsosVacuumOne.overlap
  simp_rw [window_product]
  rw [integral_fin_nat_prod_volume_eq_prod (fun i => probeKernel f (z i)),Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,probeKernel]

theorem lag_product_int (d : ℕ) (f g : ℝ→ℂ) (z : Phase d)
    (h : ∀ i, Integrable (lagKernel f g (z i))) :
    Integrable (lag (productState d f) (productState d g) z) := by
  unfold lagKernel at h
  simp_rw [funext (lag_product d f g z)]
  exact Integrable.fintype_prod h

theorem window_product_int (d : ℕ) (f : ℝ→ℂ) (z : Phase d)
    (h : ∀ i, Integrable (probeKernel f (z i))) :
    Integrable (window (productState d f) z) := by
  rw [funext (window_product d f z)]
  exact Integrable.fintype_prod h

theorem wigner_add {d : ℕ} (f g : Position d→ℂ) (z : Phase d)
    (ff : Integrable (lag f f z)) (fg : Integrable (lag f g z))
    (gf : Integrable (lag g f z)) (gg : Integrable (lag g g z)) :
    wigner (f+g) z = cross f f z+cross f g z+cross g f z+cross g g z := by
  have eq : lag (f+g) (f+g) z=lag f f z+lag f g z+lag g f z+lag g g z := by
    funext y
    simp only [lag,Pi.add_apply,star_add]
    ring
  unfold wigner cross
  rw [eq,integral_add' ((ff.add fg).add gf) gg,integral_add' (ff.add fg) gf,integral_add' ff fg]
  ring

theorem coherent_add {d : ℕ} (f g : Position d→ℂ) (z : Phase d)
    (hf : Integrable (window f z)) (hg : Integrable (window g z)) :
    coherent (f+g) z = coherent f z+coherent g z := by
  have eq : window (f+g) z=window f z+window g z := by
    funext y; simp only [window,Pi.add_apply,add_mul]
  unfold coherent
  rw [eq,integral_add' hf hg,mul_add]

theorem coherent_measurable {d : ℕ} (f : Position d→ℂ) (hf : Measurable f) :
    Measurable (coherent f) := by
  let G := fun zy : Phase d × Position d => window f zy.1 zy.2
  have m : Measurable G := by dsimp [G,window]; fun_prop
  exact measurable_const.mul m.stronglyMeasurable.integral_prod_right'.measurable

theorem wigner_measurable {d : ℕ} (f : Position d→ℂ) (hf : Measurable f) :
    Measurable (wigner f) := by
  let G := fun zy : Phase d × Position d => lag f f zy.1 zy.2
  have m : Measurable G := by dsimp [G,lag]; fun_prop
  exact measurable_const.mul m.stronglyMeasurable.integral_prod_right'.measurable

theorem coherent_scale {d : ℕ} (f : Position d→ℂ) (c : ℝ) (z : Phase d) :
    coherent (fun x => (c:ℂ)*f x) z=(c:ℂ)*coherent f z := by
  unfold coherent window
  simp only [mul_assoc,integral_const_mul]
  ring

theorem cross_scale {d : ℕ} (f : Position d→ℂ) (c : ℝ) (z : Phase d) :
    wigner (fun x => (c:ℂ)*f x) z=(c:ℂ)^2*wigner f z := by
  have eq (y : Position d) : lag (fun x => (c:ℂ)*f x) (fun x => (c:ℂ)*f x) z y =
      (c:ℂ)^2*lag f f z y := by
    unfold lag
    rw [star_mul',Complex.star_def,Complex.conj_ofReal]
    ring
  unfold wigner cross
  simp_rw [eq,integral_const_mul]
  ring

theorem area_scale {d : ℕ} (f : Position d→ℂ) (c : ℝ) :
    area (fun x => (c:ℂ)*f x)=c^2*area f := by
  unfold area Q
  simp only [Real.sqrt_sq (norm_nonneg _)]
  simp only [coherent_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,integral_const_mul,mul_pow,sq_abs]
  ring

end GagatsosProductPhase
