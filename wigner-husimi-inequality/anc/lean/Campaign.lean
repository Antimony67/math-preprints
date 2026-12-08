/-
Root of the Lean development accompanying
"On a Wigner--Husimi inequality: one-mode bounds and multimode counterexamples".
Building this file prints the axioms used by every entry point listed in the paper.
-/
import Campaign.GagatsosPhysicalMixture
import Campaign.GagatsosVacuumOne
import Campaign.GagatsosAngularInterference
import Campaign.GagatsosLocalTail
import Campaign.GagatsosMultimode
import Campaign.GagatsosThreeMode
import Campaign.GagatsosEqualWeights
import Campaign.GagatsosExactAreaStates
import Campaign.GagatsosDiluteModes
import Campaign.GagatsosMeanPhoton
import Campaign.GagatsosFockEnergy
import Campaign.GagatsosExponentialSeed
import Campaign.GagatsosGaussianSum
import Campaign.WignerWickOrthogonal
import Campaign.GagatsosWickEnergy

-- Part I: one mode
#print axioms GagatsosPhysical.pure_affine
#print axioms GagatsosPhysicalMixture.spectral_affine
#print axioms GagatsosPhysicalMixture.spectral_universal
#print axioms WignerRiceComparison.rice_strict
#print axioms GagatsosVacuumOne.sharp
#print axioms GagatsosAngularAmplitude.interference_excess
#print axioms GagatsosAngularAmplitude.hyperbolic_lower
#print axioms GagatsosLocalTail.ray_estimate
#print axioms GagatsosLocalTail.thermal_overlap

-- Part II: several modes
#print axioms GagatsosMultimode.counterexample
#print axioms GagatsosMultimode.four_gain
#print axioms GagatsosMultimode.finite_strip_margin
#print axioms GagatsosThreeMode.ten_packet_gap
#print axioms GagatsosThreeMode.twelve_packet_gap
#print axioms GagatsosThreeMode.common_weight
#print axioms GagatsosExactAreaStates.fixed_area
#print axioms GagatsosExactAreaStates.no_dimension_free_bound
#print axioms GagatsosDiluteModes.near_vacuum_unbounded
#print axioms GagatsosMeanPhoton.mean_total_photon_tends_zero
#print axioms GagatsosFockEnergy.husimi_energy
#print axioms GagatsosExponentialSeed.exponential_witness
#print axioms GagatsosGaussianSum.gaussian_sum
#print axioms WignerWickOrthogonal.orthogonal_general
#print axioms GagatsosWickEnergy.critical_cross
#print axioms GagatsosWickEnergy.critical_wigner
