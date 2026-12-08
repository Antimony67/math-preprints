import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scalar intermediate-value amplification. A finite Husimi amplitude can
be prescribed exactly while the Wigner mass grows and the energy decreases.
The inputs are the triangle estimates for a vacuum plus a small component. -/
noncomputable section
namespace GagatsosFixedAreaAmplification
open Set Filter
open scoped Topology

/-- Here u is the perturbation amplitude measured in coherent L¹ units.
The true Hilbert perturbation is at most δ_n u.  The exact output is the
square root of the desired Husimi area, so any target area strictly above
one is covered by setting a equal to its square root. -/
theorem fixed_level_with_cross (a : ℝ) (ha : 1<a) (C : ℝ) (hC : 0≤C)
    (δ L e : ℕ → ℝ) (δpos : ∀ n,0≤δ n) (epos : ∀ n,0≤e n)
    (δlim : Tendsto δ atTop (𝓝 0)) (Llim : Tendsto L atTop atTop) (elim : Tendsto e atTop (𝓝 0))
    (H W E : ℕ → ℝ → ℝ)
    (cont : ∀ᶠ n in atTop, ContinuousOn (H n) (Icc ((a-1)/2) (a+2)))
    (bounds : ∀ᶠ n in atTop, ∀ u ∈ Icc ((a-1)/2) (a+2),
      (1-δ n*u)*H n u ≤ 1+u ∧ u-1 ≤ (1+δ n*u)*H n u ∧
      u^2*L n-1-C*u ≤ (1+δ n*u)^2*W n u ∧
      (1-δ n*u)^2*E n u ≤ u^2*e n)
    (R ε : ℝ) (hR : 0≤R) (hε : 0<ε) :
    ∀ᶠ n in atTop, ∃ u ∈ Icc ((a-1)/2) (a+2),
      H n u=a ∧ R<W n u ∧ E n u<ε ∧ δ n*u<ε := by
  let lo := (a-1)/2
  let hi := a+2
  have lowpos : 0<lo := by dsimp [lo]; linarith
  have highpos : 0<hi := by dsimp [hi]; linarith
  have lh : lo≤hi := by dsimp [lo,hi]; linarith
  have small := δlim.mul_const hi
  simp only [zero_mul] at small
  have gate := small.mul_const a
  simp only [zero_mul] at gate
  have large := Llim.const_mul_atTop (sq_pos_of_pos lowpos)
  have energy := elim.const_mul (4*hi^2)
  simp only [mul_zero] at energy
  filter_upwards [cont,bounds,small.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    small.eventually_lt_const hε,gate.eventually_lt_const lowpos,gate.eventually_lt_const zero_lt_one,
    Llim.eventually_ge_atTop 0,large.eventually_gt_atTop (4*R+1+C*hi),energy.eventually_lt_const hε]
    with n hc hb dn dnε ga gb Ln Lbig Esmall
  have tpos : 0≤a := by linarith
  have dlo := mul_le_mul_of_nonneg_left lh (δpos n)
  have sepL : H n lo≤a := by
    apply (mul_le_mul_iff_right₀ (by linarith : 0<1-δ n*lo)).mp
    apply (hb lo (left_mem_Icc.mpr lh)).1.trans
    have g := (mul_le_mul_of_nonneg_right dlo tpos).trans_lt ga
    dsimp [lo] at g ⊢
    linarith only [g]
  have sepH : a≤H n hi := by
    apply (mul_le_mul_iff_right₀ (by linarith [mul_nonneg (δpos n) highpos.le] : 0<1+δ n*hi)).mp
    apply le_trans _ (hb hi (right_mem_Icc.mpr lh)).2.1
    dsimp [hi] at gb ⊢; linarith only [gb]
  obtain ⟨u,hu,huv⟩ := intermediate_value_Icc lh hc (show a∈Icc (H n lo) (H n hi) from ⟨sepL,sepH⟩)
  have pu : 0≤u := lowpos.le.trans hu.1
  have du : δ n*u<1/2 := (mul_le_mul_of_nonneg_left hu.2 (δpos n)).trans_lt dn
  have dnon : 0≤δ n*u := mul_nonneg (δpos n) pu
  have hW := (hb u hu).2.2.1
  have hE := (hb u hu).2.2.2
  refine ⟨u,hu,huv,?_,?_,(mul_le_mul_of_nonneg_left hu.2 (δpos n)).trans_lt dnε⟩
  · have l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ lowpos.le hu.1 2) Ln
    have cap : (1+δ n*u)^2 ≤ 4 := by
      have sq := pow_le_pow_left₀ (by linarith only [dnon] : 0≤1+δ n*u) (by linarith : 1+δ n*u≤2) 2
      norm_num at sq ⊢; exact sq
    by_contra! hn
    have h := (mul_le_mul_of_nonneg_left hn (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right cap hR)
    linarith only [l,Lbig,mul_le_mul_of_nonneg_left hu.2 hC,hW,h]
  · by_contra! hn
    have cap : (1/2:ℝ)^2 ≤ (1-δ n*u)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have left := (mul_le_mul_of_nonneg_right cap hε.le).trans
      (mul_le_mul_of_nonneg_left hn (sq_nonneg _))
    have right := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pu hu.2 2) (epos n)
    linarith only [left,hE,right,Esmall]

/-- Specialization to the exact coherent–vacuum cross mass. -/
theorem fixed_level (a : ℝ) (ha : 1<a)
    (δ L e : ℕ → ℝ) (δpos : ∀ n,0≤δ n) (epos : ∀ n,0≤e n)
    (δlim : Tendsto δ atTop (𝓝 0)) (Llim : Tendsto L atTop atTop) (elim : Tendsto e atTop (𝓝 0))
    (H W E : ℕ → ℝ → ℝ)
    (cont : ∀ᶠ n in atTop, ContinuousOn (H n) (Icc ((a-1)/2) (a+2)))
    (bounds : ∀ᶠ n in atTop, ∀ u ∈ Icc ((a-1)/2) (a+2),
      (1-δ n*u)*H n u ≤ 1+u ∧ u-1 ≤ (1+δ n*u)*H n u ∧
      u^2*L n-1-2*u ≤ (1+δ n*u)^2*W n u ∧
      (1-δ n*u)^2*E n u ≤ u^2*e n)
    (R ε : ℝ) (hR : 0≤R) (hε : 0<ε) :
    ∀ᶠ n in atTop, ∃ u ∈ Icc ((a-1)/2) (a+2),
      H n u=a ∧ R<W n u ∧ E n u<ε ∧ δ n*u<ε :=
  fixed_level_with_cross a ha 2 (by norm_num) δ L e δpos epos δlim Llim elim H W E
    cont bounds R ε hR hε

#print axioms fixed_level_with_cross
#print axioms fixed_level
end GagatsosFixedAreaAmplification
