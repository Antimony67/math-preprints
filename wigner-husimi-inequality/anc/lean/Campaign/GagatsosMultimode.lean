import Campaign.GagatsosThreeMode
import Campaign.GagatsosFourMode

/-! Normalized counterexamples to the multimode sharp Wigner--Husimi
inequality, with an explicit strict gain in four modes. -/
noncomputable section
namespace GagatsosMultimode
open MeasureTheory GagatsosProductPhase

/-- The full dimension range: for every d at least three, both objective
integrals are finite and in the opposite strict order to the proposed bound. -/
theorem counterexample (d : ℕ) (hd : 3≤d) :
    ∃ f : Position d → ℂ, MemLp f 2 ∧ (∫ x, ‖f x‖^2)=1 ∧
      Integrable (fun z => ‖wigner f z‖) ∧ Integrable (fun z => Real.sqrt (Q f z)) ∧
      area f < ∫ z, ‖wigner f z‖ := by
  by_cases h : d=3
  · subst d; exact GagatsosThreeMode.counterexample
  · exact ⟨_,GagatsosFourMode.counterexample_from_four d (by omega)⟩

/-- This gain applies to the normalized state itself. -/
theorem four_gain :
    let f := GagatsosFourMode.normalized 4 8
    (132/125:ℝ)*area f < ∫ z, ‖wigner f z‖ := by
  let g := GagatsosFourMode.cat 4 8
  let e := ∫ x, ‖g x‖^2
  let c := (Real.sqrt e)⁻¹
  have ground := GagatsosFourMode.normalized_info 4 8 (by norm_num)
  have defn : GagatsosFourMode.normalized 4 8 = fun x => (c:ℂ)*g x := rfl
  have ce : 0 < c := by
    have n : c≠0 := by
      intro bad
      rw [defn,bad] at ground
      simp at ground
    exact lt_of_le_of_ne (inv_nonneg.mpr (Real.sqrt_nonneg _)) n.symm
  have B := (GagatsosFourMode.area_upper 4 8 (by norm_num)).2
  have W := (GagatsosFourMode.wigner_lower 4 8 (by norm_num)).2
  have compare : (132/125:ℝ)*(4*((8+(8:ℝ)⁻¹)/2)^4) <
      9/8*(Real.sqrt (GagatsosGaussianPackets.width 8))^4-2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul (Real.sqrt _) 2 2,
      Real.sq_sqrt (GagatsosGaussianPackets.width_pos 8 (by norm_num)).le]
    norm_num [GagatsosGaussianPackets.width]
  have raw := ((mul_le_mul_of_nonneg_left B (by norm_num : 0≤(132/125:ℝ))).trans_lt compare).trans_le W
  have nw (z : Phase 4) : ‖wigner (GagatsosFourMode.normalized 4 8) z‖=c^2*‖wigner g z‖ := by
    rw [defn,cross_scale,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  change (132/125:ℝ)*area (GagatsosFourMode.normalized 4 8) < _
  simp_rw [nw,integral_const_mul]
  rw [defn,area_scale,mul_left_comm]
  exact mul_lt_mul_of_pos_left raw (sq_pos_of_pos ce)

/-- The final scalar comparison in the separate paper proof at a specified
finite separation. This does not assume that the limiting theorem itself
supplies a numerical rate. -/
theorem finite_strip_margin {B : ℝ} (hB : 10^6≤B) :
    2001/2000 < (1-Real.pi*(8/512^2))*
      GagatsosFinitePacketAngles.crossRatio 12 GagatsosFinitePacketAngles.finiteFilter -
      (264/Real.pi+12)/(144*B) := by
  let t := GagatsosFinitePacketAngles.finiteFilter
  have tpos : 0<t := by norm_num [t,GagatsosFinitePacketAngles.finiteFilter]
  have rad := (mul_lt_mul_of_pos_left GagatsosFinitePacketAngles.twelve_limit (sq_pos_of_pos tpos)).trans_le
    (GagatsosFinitePacketAngles.retain_limit 12 (by decide) t tpos (by norm_num [t,GagatsosFinitePacketAngles.finiteFilter]))
  have coeff : 1-(4:ℝ)*(8/512^2) ≤ 1-Real.pi*(8/512^2) := by linarith [Real.pi_lt_four]
  have h := mul_le_mul coeff rad.le (by positivity : 0≤t^2*(1251/1250:ℝ)) (by linarith [Real.pi_lt_four] : 0≤1-Real.pi*(8/512^2))
  have loss : (264/Real.pi+12)/(144*B) ≤ 100/(144*(10:ℝ)^6) := by
    apply div_le_div₀ (by norm_num)
    · have p : 264/Real.pi ≤ 88 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
      linarith
    · norm_num
    · linarith only [hB]
  dsimp [t,GagatsosFinitePacketAngles.finiteFilter] at h
  unfold GagatsosFinitePacketAngles.finiteFilter
  norm_num at h loss ⊢
  linarith

#print axioms counterexample
#print axioms four_gain
#print axioms finite_strip_margin
end GagatsosMultimode
