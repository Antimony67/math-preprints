import Campaign.WignerHusimi
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Topology.CompactOpen

/-! Joint continuity of the ordinary Wigner integral on phase space for every
square-integrable signal. Translation is strongly continuous in L², the
Hölder product of the two translated factors is continuous in L¹, and the
Fourier transform carries L¹ continuously into bounded continuous functions. -/
noncomputable section
namespace WignerL2Continuity
open MeasureTheory Complex
open scoped FourierTransform BoundedContinuousFunction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem continuous_wigner (f : E → ℂ) (hf : MemLp f 2) :
    Continuous (fun z : E×E => WignerHusimi.wigner f z.1 z.2) := by
  let g := hf.toLp f
  let gstar := hf.star.toLp (star f)
  let A (q : E) : C(E,E) := ⟨fun t => q+t,continuous_const.add continuous_id⟩
  let B (q : E) : C(E,E) := ⟨fun t => q-t,continuous_const.sub continuous_id⟩
  have hA : Continuous A := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun x : E×E => x.1+x.2)
    exact continuous_fst.add continuous_snd)
  have hB : Continuous B := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun x : E×E => x.1-x.2)
    exact continuous_fst.sub continuous_snd)
  have ma (q : E) : MeasurePreserving (A q) volume volume := measurePreserving_add_left volume q
  have mb (q : E) : MeasurePreserving (B q) volume volume := volume.measurePreserving_sub_left q
  let L (q : E) := Lp.compMeasurePreserving (A q) (ma q) g
  let R (q : E) := Lp.compMeasurePreserving (B q) (mb q) gstar
  have hL : Continuous L := continuous_const.compMeasurePreservingLp hA ma ENNReal.ofNat_ne_top
  have hR : Continuous R := continuous_const.compMeasurePreservingLp hB mb ENNReal.ofNat_ne_top
  let P := (ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure E) 2 2 1
  let C (q : E) := P (L q) (R q)
  have hC : Continuous C := (P.continuous.comp hL).clm_apply hR
  have lag (q : E) : (fun t : E => C q t) =ᵐ[volume] fun t => f (q+t)*star (f (q-t)) := by
    have mul_ae := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) (L q) (R q)
    filter_upwards [mul_ae,Lp.coeFn_compMeasurePreserving g (ma q),
      Lp.coeFn_compMeasurePreserving gstar (mb q),(ma q).quasiMeasurePreserving.ae hf.coeFn_toLp,
      (mb q).quasiMeasurePreserving.ae hf.star.coeFn_toLp] with t hm hl hr ha hb
    change C q t = (L q t)*(R q t) at hm
    rw [hm]
    rw [show L q t = f (q+t) from hl.trans ha,show R q t = star (f (q-t)) from hr.trans hb]
  let F := Real.Lp.fourierTransformCLM E ℂ
  have eq (z : E×E) : WignerHusimi.wigner f z.1 z.2 = F (C z.1) z.2 := by
    exact (Real.fourier_congr_ae (lag z.1) z.2).symm
  simp_rw [eq]
  exact continuous_eval.comp (((F.continuous.comp hC).comp continuous_fst).prodMk continuous_snd)

end WignerL2Continuity
