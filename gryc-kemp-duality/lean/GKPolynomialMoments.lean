import GagatsosFockGaussianMoments
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Scaled degree-truncated polynomial moments for the Gryc--Kemp pairing.
The circular probability measure has density exp(-‖z‖²)/π. -/
noncomputable section
namespace GKPolynomialMoments
open MeasureTheory Complex Finset Polynomial GagatsosFockGaussianMoments
open scoped ComplexConjugate Polynomial

/-- The common finite moment for the linear pairing and the weighted second moment. -/
def moment (N : ℕ) (P : ℂ[X]) (t : ℝ) : ℝ :=
  ∑ i ∈ range N, t^i * ‖P.coeff i‖^2 * (i.factorial : ℝ)

private def series (N : ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ range N, a i*z^i

private theorem finite_pair (N : ℕ) (a b : ℕ → ℂ) :
    Integrable (fun z => series N a z * conj (series N b z)) gauss ∧
    (∫ z, series N a z * conj (series N b z) ∂gauss) =
      ∑ i ∈ range N, (a i*conj (b i))*(i.factorial:ℂ) := by
  let term (i j : ℕ) (z : ℂ) := (a i*conj (b j))*(z^i*conj z^j)
  have hi (i j : ℕ) : Integrable (term i j) gauss :=
    (mixed_integrable i j).const_mul _
  have hm (i j : ℕ) : (∫ z:ℂ, z^i*conj z^j ∂gauss) =
      if i=j then (i.factorial:ℂ) else 0 := by
    simpa only [Complex.star_def] using mixed i j
  have point (z : ℂ) :
      series N a z * conj (series N b z) = ∑ i ∈ range N, ∑ j ∈ range N, term i j z := by
    unfold series
    rw [map_sum,Finset.sum_mul]
    apply sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro j _
    simp only [term,map_mul,map_pow]
    ring
  constructor
  · simp_rw [point]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  · simp_rw [point]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
    apply sum_congr rfl; intro i hiN
    rw [integral_finsetSum _ (fun j _ => hi i j),Finset.sum_eq_single_of_mem i hiN]
    · change (∫ z:ℂ, (a i*conj (b i))*(z^i*conj z^i) ∂gauss) = _
      rw [integral_const_mul,hm,ite_eq_left rfl]
    · intro j _ hj
      change (∫ z:ℂ, (a i*conj (b j))*(z^i*conj z^j) ∂gauss)=0
      rw [integral_const_mul,hm,ite_eq_right (Ne.symm hj),mul_zero]

private theorem eval_scale (N : ℕ) (P : ℂ[X]) (hP : P.natDegree<N) (t : ℝ) (z : ℂ) :
    P.eval ((t:ℂ)*z)=series N (fun i => P.coeff i*(t:ℂ)^i) z := by
  rw [Polynomial.eval_eq_sum_range' hP,series]
  apply Finset.sum_congr rfl; intro i _
  rw [mul_pow,mul_assoc]

/-- Pairing of two real radial dilations of the same polynomial. -/
theorem inner_scales (N : ℕ) (P : ℂ[X]) (hP : P.natDegree<N) (s t : ℝ) :
    Integrable (fun z:ℂ => P.eval ((s:ℂ)*z) * conj (P.eval ((t:ℂ)*z))) gauss ∧
    (∫ z:ℂ, P.eval ((s:ℂ)*z) * conj (P.eval ((t:ℂ)*z)) ∂gauss) =
      (moment N P (s*t) : ℂ) := by
  simp_rw [eval_scale N P hP]
  obtain ⟨hi,he⟩ := finite_pair N (fun i => P.coeff i*(s:ℂ)^i) (fun i => P.coeff i*(t:ℂ)^i)
  refine ⟨hi,he.trans ?_⟩
  unfold moment
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  simp only [map_mul,map_pow,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,mul_pow]
  have gram := Complex.mul_conj' (P.coeff i)
  linear_combination ((s:ℂ)^i*(t:ℂ)^i*(i.factorial:ℂ))*gram

theorem pairing (N : ℕ) (P : ℂ[X]) (hP : P.natDegree<N) (t : ℝ) :
    (∫ z:ℂ, P.eval ((t:ℂ)*z) * conj (P.eval z) ∂gauss) = (moment N P t : ℂ) := by
  simpa only [Complex.ofReal_one,one_mul,mul_one] using (inner_scales N P hP t 1).2

theorem second_gauss (N : ℕ) (P : ℂ[X]) (hP : P.natDegree<N) (r : ℝ) :
    (∫ z:ℂ, ‖P.eval ((r:ℂ)*z)‖^2 ∂gauss) = moment N P (r^2) := by
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal,pow_two r,←(inner_scales N P hP r r).2]
  apply integral_congr_ae
  filter_upwards with z
  rw [Complex.mul_conj',Complex.ofReal_pow]

/-- Explicit Lebesgue density of the standard planar complex Gaussian. -/
theorem density (F : ℂ→ℝ) :
    (∫z:ℂ,F z ∂gauss) = Real.pi⁻¹*(∫ z:ℂ,F z*Real.exp (-‖z‖^2)) := by
  unfold gauss
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),←integral_const_mul]
  apply integral_congr_ae; filter_upwards with z
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  ring

/-- Turn the normalized Lebesgue Gaussian of precision t into the standard
circular Gaussian. The real Jacobian in complex dimension one is t. -/
theorem gaussian_scale (F : ℂ→ℝ) {t : ℝ} (ht : 0<t) :
    (t/Real.pi)*(∫ z:ℂ,F z*Real.exp (-t*‖z‖^2)) =
      ∫ z:ℂ,F (z/(Real.sqrt t:ℂ)) ∂gauss := by
  let r := Real.sqrt t
  have hr : 0<r := Real.sqrt_pos.mpr ht
  have hrs : r^2=t := Real.sq_sqrt ht.le
  let kernel (z:ℂ) := F z*Real.exp (-t*‖z‖^2)
  have sc := Measure.integral_comp_inv_smul volume kernel r
  rw [Complex.finrank_real_complex,hrs,abs_of_pos ht,smul_eq_mul] at sc
  have pt (z:ℂ) : kernel (r⁻¹ • z) = F (z/(Real.sqrt t:ℂ))*Real.exp (-‖z‖^2) := by
    have eq : r⁻¹ • z = z/(Real.sqrt t:ℂ) := by
      rw [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
    have en : -t*‖r⁻¹ • z‖^2 = -‖z‖^2 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),mul_pow,inv_pow,hrs]
      rw [neg_mul,←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]
    change F (r⁻¹ • z)*Real.exp (-t*‖r⁻¹ • z‖^2)=_
    rw [en,eq]
  simp_rw [pt] at sc
  rw [density,sc]
  dsimp only [kernel]
  ring

theorem second (N : ℕ) (P : ℂ[X]) (hP : P.natDegree<N) {t : ℝ} (ht : 0<t) :
    (t/Real.pi)*(∫ z:ℂ, ‖P.eval ((t:ℂ)*z)‖^2 * Real.exp (-t*‖z‖^2)) =
      moment N P t := by
  rw [gaussian_scale (fun z:ℂ => ‖P.eval ((t:ℂ)*z)‖^2) ht]
  have ht' : (Real.sqrt t:ℂ)^2=(t:ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  have hr : (Real.sqrt t:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have point (z:ℂ) : (t:ℂ)*(z/(Real.sqrt t:ℂ))=(Real.sqrt t:ℂ)*z := by
    rw [←ht']; field_simp [hr]
  simp_rw [point]
  rw [second_gauss N P hP (Real.sqrt t),Real.sq_sqrt ht.le]

theorem quartic (N : ℕ) (P : ℂ[X]) (hP : (P^2).natDegree<N) :
    (∫ z:ℂ, ‖P.eval (z/(Real.sqrt 2:ℂ))‖^4 ∂gauss) =
      moment N (P^2) (1/2) := by
  let r := (Real.sqrt 2)⁻¹
  have hs : r^2=(1/2:ℝ) := by
    simp [r,inv_pow,Real.sq_sqrt (by norm_num : 0≤(2:ℝ)),one_div]
  have point (z:ℂ) : ‖P.eval (z/(Real.sqrt 2:ℂ))‖^4 =
      ‖(P^2).eval ((r:ℂ)*z)‖^2 := by
    have hz : (r:ℂ)*z=z/(Real.sqrt 2:ℂ) := by
      dsimp [r]; rw [Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
    rw [hz,Polynomial.eval_pow,norm_pow,←pow_mul]
  simp_rw [point]
  rw [second_gauss N (P^2) hP r,hs]

theorem quartic_volume (N : ℕ) (P : ℂ[X]) (hP : (P^2).natDegree<N) :
    (2/Real.pi)*(∫ z:ℂ, ‖P.eval z‖^4 * Real.exp (-(2:ℝ)*‖z‖^2)) =
      moment N (P^2) (1/2) := by
  rw [gaussian_scale (fun z:ℂ => ‖P.eval z‖^4) (by norm_num : (0:ℝ)<2)]
  exact quartic N P hP

#print axioms pairing
#print axioms second
#print axioms quartic_volume
end GKPolynomialMoments
