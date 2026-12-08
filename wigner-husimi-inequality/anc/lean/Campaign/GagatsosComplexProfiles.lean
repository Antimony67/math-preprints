import Campaign.GagatsosComplexPacketMass
import Campaign.GagatsosProductPhase

/-! Tensor Gaussian profiles in physical phase space. Their vacuum-overlap
weights equalize the Husimi amplitudes for every complex precision. -/
noncomputable section
namespace GagatsosComplexPackets
open MeasureTheory Complex
open GagatsosProductPhase (Phase Position productState)
open scoped ComplexConjugate

/-- The vacuum-overlap weight is applied once per mode. -/
def profile (d : ℕ) (A : ℂ) (x : Position d) : ℂ :=
  ((‖overlap A 1‖^d : ℝ):ℂ)*productState d (packet A) x

theorem profile_continuous (d : ℕ) (A : ℂ) : Continuous (profile d A) := by
  unfold profile productState packet; fun_prop

theorem profile_memLp (d : ℕ) (A : ℂ) (hA : 0<A.re) : MemLp (profile d A) 2 := by
  have h : MemLp (productState d (packet A)) 2 := by
    have hc : Continuous (productState d (packet A)) := by unfold productState packet; fun_prop
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    apply Integrable.of_integral_ne_zero
    simp only [productState,norm_prod,←Finset.prod_pow]
    rw [integral_fintype_prod_volume_eq_pow (fun x => ‖packet A x‖^2),packet_mass A hA,one_pow]
    exact one_ne_zero
  exact h.const_mul _

private theorem scaled_cross {d : ℕ} (f g : Position d→ℂ) (a b : ℝ) (z : Phase d) :
    GagatsosProductPhase.cross (fun x => (a:ℂ)*f x) (fun x => (b:ℂ)*g x) z =
    ((a*b:ℝ):ℂ)*GagatsosProductPhase.cross f g z := by
  have e (y : Position d) : GagatsosProductPhase.lag (fun x => (a:ℂ)*f x) (fun x => (b:ℂ)*g x) z y =
      ((a*b:ℝ):ℂ)*GagatsosProductPhase.lag f g z y := by
    unfold GagatsosProductPhase.lag
    simp only [star_mul',Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  unfold GagatsosProductPhase.cross
  simp_rw [e,integral_const_mul]
  ring

/-- The measured cross term is a product of true one-dimensional lag integrals. -/
theorem profile_cross_value (d : ℕ) (A B : ℂ) (z : Phase d) :
    GagatsosProductPhase.cross (profile d A) (profile d B) z =
      ((‖overlap A 1‖^d*‖overlap B 1‖^d:ℝ):ℂ)*∏ i, GagatsosGaussianPackets.cross (packet A) (packet B) (z i).1 (z i).2 := by
  unfold profile
  rw [scaled_cross,GagatsosProductPhase.cross_product]
  rfl

/-- Total variation of the genuine tensor cross-Wigner field on product
Lebesgue space, with weights retained. -/
theorem profile_cross_mass (d : ℕ) (A B : ℂ) (hA : 0<A.re) (hB : 0<B.re) :
    (∫ z : Phase d, ‖GagatsosProductPhase.cross (profile d A) (profile d B) z‖)=
      (‖overlap A 1‖*‖overlap B 1‖/‖overlap A B‖)^d := by
  simp only [profile_cross_value,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _),norm_prod,integral_const_mul]
  rw [integral_fintype_prod_volume_eq_pow (fun z : ℝ×ℝ => ‖GagatsosGaussianPackets.cross (packet A) (packet B) z.1 z.2‖),physical_cross_mass A B hA hB,Fintype.card_fin]
  simp only [div_eq_mul_inv,mul_pow]

theorem profile_cross_integrable (d : ℕ) (A B : ℂ) (hA : 0<A.re) (hB : 0<B.re) :
    Integrable (GagatsosProductPhase.cross (profile d A) (profile d B)) := by
  have hm : Continuous (GagatsosProductPhase.cross (profile d A) (profile d B)) := by
    simp_rw [show GagatsosProductPhase.cross (profile d A) (profile d B) = fun z => _ from funext (profile_cross_value d A B)]
    simp only [physical_cross_eq,cross_value A B hA hB]; unfold quad; fun_prop
  apply (integrable_norm_iff hm.aestronglyMeasurable).mp
  apply Integrable.of_integral_ne_zero
  rw [profile_cross_mass d A B hA hB]
  exact pow_ne_zero _ (div_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr (overlap_ne_zero A 1 hA (by norm_num)))
    (norm_ne_zero_iff.mpr (overlap_ne_zero B 1 hB (by norm_num)))) (norm_ne_zero_iff.mpr (overlap_ne_zero A B hA hB)))

/-- Every weighted profile has the same integral of the square root of
its physical Husimi density. -/
theorem profile_coherent_mass (d : ℕ) (A : ℂ) (hA : 0<A.re) :
    (∫ z : Phase d, ‖GagatsosProductPhase.coherent (profile d A) z‖)=(Real.sqrt (8*Real.pi))^d := by
  unfold profile
  simp only [GagatsosProductPhase.coherent_scale,GagatsosProductPhase.coherent_product,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _),norm_prod,GagatsosProductPhase.norm_oneCoherent,integral_const_mul]
  rw [integral_fintype_prod_volume_eq_pow (fun z : ℝ × ℝ => Real.sqrt (GagatsosVacuumOne.Q (packet A) z.1 z.2)),husimi_root_mass A hA,Fintype.card_fin,←mul_pow]
  rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (overlap_ne_zero A 1 hA (by norm_num)))]

theorem profile_coherent_integrable (d : ℕ) (A : ℂ) (hA : 0<A.re) :
    Integrable (GagatsosProductPhase.coherent (profile d A)) := by
  apply (integrable_norm_iff (GagatsosProductPhase.coherent_measurable _ (profile_continuous d A).measurable).aestronglyMeasurable).mp
  apply Integrable.of_integral_ne_zero
  rw [profile_coherent_mass d A hA]
  positivity

/-- The normalized physical tensor cross mass is precisely the Cayley-disk
chord to the half-dimensional power. -/
theorem profile_cross_siegel (d : ℕ) (A B : ℂ) (hA : 0<A.re) (hB : 0<B.re) :
    (∫ z : Phase d, ‖GagatsosProductPhase.cross (profile d A) (profile d B) z‖)=
      ‖1-conj (zeta A)*zeta B‖^((d:ℝ)/2) := by
  rw [profile_cross_mass d A B hA hB,←siegel_overlap_ratio A B hA hB]
  let c := ‖overlap A 1‖*‖overlap B 1‖/‖overlap A B‖
  change c^d=(c^2)^((d:ℝ)/2)
  have hn : 0≤c := by dsimp [c]; positivity
  rw [← Real.rpow_natCast c 2,← Real.rpow_mul hn]
  rw [show (↑(2:ℕ):ℝ)*((d:ℝ)/2)=(d:ℝ) by push_cast; ring,Real.rpow_natCast]

end GagatsosComplexPackets
