import Campaign.WignerPostselection
import Campaign.GagatsosOscillatoryPackets
import Mathlib.Tactic.Module

/-! Translation of each input of the actual cross-Wigner Fourier integral.
The variables have Mathlib's symmetric-lag Fourier scaling. -/
noncomputable section
namespace GagatsosPacketCovariance
open Complex MeasureTheory WignerPostselection
open scoped RealInnerProductSpace FourierTransform
open GagatsosOscillatoryPackets
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem cross_translate (g h : E → ℂ) (a b q p : E) :
    cross (fun x => g (x-a)) (fun x => h (x-b)) q p =
    cis (-Real.pi*⟪a-b,p⟫) * cross g h (q-(1/2:ℝ) • (a+b)) p := by
  let m := (1/2:ℝ) • (a+b)
  let d := (1/2:ℝ) • (a-b)
  let K := fun t : E => Complex.exp ((-2*Real.pi*⟪t,p⟫:ℝ)*I) *
    (g (q+t-a)*star (h (q-t-b)))
  have eq : cross (fun x => g (x-a)) (fun x => h (x-b)) q p = ∫ t,K t := by
    rw [cross,Real.fourier_eq']; rfl
  rw [eq,←integral_add_right_eq_self K d,cross,Real.fourier_eq',←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have ea : q+(t+d)-a=q-m+t := by dsimp [d,m]; module
  have eb : q-(t+d)-b=q-m-t := by dsimp [d,m]; module
  dsimp only [K]
  rw [ea,eb,inner_add_left,show ⟪d,p⟫=(1/2:ℝ)*⟪a-b,p⟫ by dsimp only [d]; rw [real_inner_smul_left]]
  simp only [smul_eq_mul]
  have ei : Complex.exp ((-2*Real.pi*(⟪t,p⟫+(1/2:ℝ)*⟪a-b,p⟫):ℝ)*I) =
      cis (-Real.pi*⟪a-b,p⟫)*Complex.exp ((-2*Real.pi*⟪t,p⟫:ℝ)*I) := by
    unfold cis
    rw [←Complex.exp_add]
    congr 1
    push_cast; ring
  rw [ei]; ring

end GagatsosPacketCovariance
