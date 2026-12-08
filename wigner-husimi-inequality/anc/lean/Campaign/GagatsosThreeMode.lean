import Campaign.GagatsosFilteredPacketMass
import Campaign.GagatsosComplexProfiles
import Campaign.GagatsosPhysicalPacketNorm
import Campaign.GagatsosPacketCenters

/-! A three-mode counterexample made of a finite sum of translated, squeezed
Gaussian product wavefunctions. Both sides below are built from the physical
Lebesgue integrals at Planck constant one. -/
noncomputable section
namespace GagatsosThreeMode
open MeasureTheory Filter Finset
open GagatsosProductPhase GagatsosComplexPackets GagatsosPacketCenters
open GagatsosFilteredPacketMass GagatsosFinitePacketAngles
open scoped ComplexConjugate Topology

def precAt {K : ℕ} (i : Fin K) : ℂ := precision finiteFilter i
private theorem prec_pos {K : ℕ} (i : Fin K) : 0 < (precAt i).re :=
  precision_pos _ (by norm_num [finiteFilter]) (by norm_num [finiteFilter]) i

def wave {K : ℕ} (i : Fin K) := profile 3 (precAt i)
def packetSum (K : ℕ) (R : ℝ) := GagatsosPhysicalPackets.translatedWave (wave (K:=K)) center R

private def massEntry {K : ℕ} (i j : Fin K) : ℝ :=
  (‖overlap (precAt i) 1‖ * ‖overlap (precAt j) 1‖ / ‖overlap (precAt i) (precAt j)‖)^3

private theorem overlap_symm (A B : ℂ) : ‖overlap A B‖=‖overlap B A‖ := by
  have e : star (overlap A B) = overlap B A := by
    unfold overlap
    rw [Complex.star_def,←integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    simp [mul_comm]
  rw [←e,norm_star]

private theorem offdiag_bound (K : ℕ) :
    (2/Real.pi)*(∑ i : Fin K,∑ j : Fin K, if i=j then 0 else massEntry i j) ≤
      ∑ u : GagatsosPacketAssembly.Pair (Fin K),GagatsosPhysicalPackets.pairMass wave u := by
  let F (i j : Fin K) := (2/Real.pi)*(if i=j then 0 else massEntry i j)
  have symm (i j : Fin K) : F i j=F j i := by
    by_cases h:i=j
    · subst j; rfl
    · simp only [F,ite_eq_right h,ite_eq_right (Ne.symm h),massEntry]
      rw [overlap_symm (precAt i) (precAt j),mul_comm ‖overlap (precAt i) 1‖]
  simp_rw [Finset.mul_sum]
  change (∑ i,∑ j,F i j) ≤ _
  rw [GagatsosPacketAssembly.gather F symm]
  apply Finset.sum_le_sum
  intro u _
  unfold GagatsosPhysicalPackets.pairMass
  by_cases h : u.1.1=u.1.2
  · simp only [F,ite_eq_left h,mul_zero,one_mul]
    exact integral_nonneg (fun _ => norm_nonneg _)
  · simp only [F,ite_eq_right h,wave,profile_cross_mass _ _ _ (prec_pos _) (prec_pos _),massEntry]
    apply le_of_eq
    ring

private theorem coherent_sum (K : ℕ) :
    (∑ i : Fin K, ∫ z, ‖GagatsosProductPhase.coherent (wave i) z‖)^2/(8*Real.pi)^3=(K:ℝ)^2 := by
  simp only [wave,profile_coherent_mass _ _ (prec_pos _),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow]
  rw [←pow_mul,(Nat.mul_comm 3 2),pow_mul,Real.sq_sqrt (by positivity)]
  field_simp

private theorem mass_gap (K : ℕ) (hK : (K:ℝ)^2 <
    (2/Real.pi)*(∑ i : Fin K, ∑ j : Fin K, if i=j then 0 else massEntry i j)) :
    (∑ i : Fin K,∫ z, ‖GagatsosProductPhase.coherent (wave i) z‖)^2/(8*Real.pi)^3 <
      ∑ u : GagatsosPacketAssembly.Pair (Fin K),GagatsosPhysicalPackets.pairMass wave u := by
  rw [coherent_sum]
  exact hK.trans_le (offdiag_bound K)

/-- The state has unit norm, finite Wigner and Husimi objectives, and violates
the proposed physical three-mode inequality. -/
def violates (g : Position 3 → ℂ) : Prop :=
  MemLp g 2 ∧ (∫ x, ‖g x‖^2)=1 ∧ Integrable (fun z=>‖wigner g z‖) ∧
    Integrable (fun z=>Real.sqrt (Q g z)) ∧ area g < ∫ z, ‖wigner g z‖

def state (K : ℕ) (R : ℝ) := GagatsosPhysicalPackets.normalized (packetSum K R)

private theorem wave_gap (K : ℕ) (hK : (K:ℝ)^2 <
    (2/Real.pi)*(∑ i : Fin K, ∑ j : Fin K, if i=j then 0 else massEntry i j)) :
    ∀ᶠ R : ℝ in atTop, violates (state K R) := by
  obtain ⟨⟨δ,hδ,sep⟩,⟨ε,hε,sp⟩⟩ := packet_spacing K
  exact GagatsosPhysicalPackets.eventual_normalized_gap wave center (fun i => profile_memLp _ _ (prec_pos i))
    (fun i j => profile_cross_integrable _ _ _ (prec_pos i) (prec_pos j))
    (fun i => profile_coherent_integrable _ _ (prec_pos i)) (center_injective K) δ ε hδ hε sep sp (mass_gap K hK)

/-- Ten packets at a fixed finite squeezing parameter give a normalized
violation for all sufficiently large finite separations. -/
theorem ten_packet_gap : ∀ᶠ R : ℝ in atTop, violates (state 10 R) :=
  wave_gap 10 ten_actual_gap

theorem twelve_packet_gap : ∀ᶠ R : ℝ in atTop, violates (state 12 R) :=
  wave_gap 12 twelve_actual_gap

/-- No separation, packet mass inequality, or limit is assumed. -/
theorem counterexample : ∃ g : Position 3 → ℂ, violates g := by
  obtain ⟨R,hR⟩ := ten_packet_gap.exists
  exact ⟨state 10 R,hR⟩

#print axioms ten_packet_gap
#print axioms twelve_packet_gap
#print axioms counterexample
end GagatsosThreeMode
