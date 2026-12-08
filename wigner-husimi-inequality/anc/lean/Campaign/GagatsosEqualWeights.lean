import Campaign.GagatsosThreeMode

/-! The seemingly profile-dependent weights in the packet assembly agree
exactly when all Cayley-disk points have the same radius. -/
noncomputable section
namespace GagatsosThreeMode
open MeasureTheory Complex GagatsosComplexPackets GagatsosFilteredPacketMass GagatsosFinitePacketAngles
open scoped ComplexConjugate

private theorem overlap_self (A : ℂ) (hA : 0<A.re) : overlap A A=1 := by
  unfold overlap
  simp_rw [Complex.star_def,Complex.mul_conj,←Complex.sq_norm]
  rw [integral_complex_ofReal,packet_mass A hA]
  norm_num

theorem vacuum_overlap_fourth {K : ℕ} (i : Fin K) :
    ‖overlap (precAt i) 1‖^4 = 1-finiteFilter^2 := by
  let A := precAt i
  have hp : 0<A.re := precision_pos _ (by norm_num [finiteFilter]) (by norm_num [finiteFilter]) i
  have eq := siegel_overlap_ratio A A hp hp
  rw [overlap_self A hp,norm_one,div_one,←sq,←pow_mul] at eq
  have hz : ‖zeta A‖=finiteFilter := by
    rw [show A=precision finiteFilter i from rfl, zeta_precision _ (by norm_num [finiteFilter]) (by norm_num [finiteFilter]),norm_diskPoint _ (by norm_num [finiteFilter])]
  rw [Complex.normSq_eq_conj_mul_self.symm,←Complex.sq_norm,hz] at eq
  have h0 : 0≤1-finiteFilter^2 := by norm_num [finiteFilter]
  simpa only [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg h0] using eq

theorem common_weight {K : ℕ} (i j : Fin K) :
    ‖overlap (precAt i) 1‖^3 = ‖overlap (precAt j) 1‖^3 := by
  have same := (vacuum_overlap_fourth i).trans (vacuum_overlap_fourth j).symm
  have e := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (4:ℕ) ≠ 0)).mp same
  rw [e]

#print axioms common_weight
end GagatsosThreeMode
