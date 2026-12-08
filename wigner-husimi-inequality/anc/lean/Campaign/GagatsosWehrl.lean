import Campaign.GagatsosCoherentParity
import Campaign.WignerBargmann
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The sharp comparison of the coherent-amplitude L¹ and L² norms in one mode.
This is the special case p=1, q=2 of Carlen's coherent-norm theorem,
J. Funct. Anal. 97 (1991), 231–249, DOI 10.1016/0022-1236(91)90022-W.
The proof averages an entire product on circles and integrates its Gaussian weight. -/
noncomputable section
namespace GagatsosWehrl
open MeasureTheory Complex Set Real
open GagatsosCoherentParity
open scoped Topology

private def rot (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := cis θ * z
  invFun z := cis (-θ) * z
  left_inv z := by change cis (-θ)*(cis θ*z) = z; rw [←mul_assoc,cis_mul,neg_add_cancel]; simp [cis]
  right_inv z := by change cis θ*(cis (-θ)*z) = z; rw [←mul_assoc,cis_mul,add_neg_cancel]; simp [cis]
  map_add' _ _ := mul_add _ _ _
  map_smul' k z := by simp [Algebra.smul_def]; ring
  norm_map' z := by simp [cis_norm]

private theorem rotation_average (K : ℂ → ℝ) (hK : Continuous K) (hi : Integrable K) :
    Integrable (fun s : ℂ => Real.circleAverage (fun w : ℂ => K (w*s)) 0 1) ∧
    (∫ s : ℂ, Real.circleAverage (fun w : ℂ => K (w*s)) 0 1) = ∫ s : ℂ, K s := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2*Real.pi))
  let J (v : ℝ × ℂ) := K (cis v.1 * v.2)
  have hc : Continuous J := by unfold J cis; fun_prop
  have hj : Integrable J (μ.prod volume) := by
    rw [integrable_prod_iff hc.aestronglyMeasurable]
    constructor
    · exact ae_of_all _ fun θ => ((rot θ).measurePreserving.integrable_comp hi.1).2 hi
    · have h (θ : ℝ) : (∫ s : ℂ, ‖J (θ,s)‖) = ∫ s : ℂ, ‖K s‖ :=
        (rot θ).measurePreserving.integral_comp (rot θ).toHomeomorph.measurableEmbedding (fun s => ‖K s‖)
      simp_rw [h]
      dsimp [μ]
      exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have e (s : ℂ) : Real.circleAverage (fun w : ℂ => K (w*s)) 0 1 =
      (2*Real.pi)⁻¹*(∫ θ, J (θ,s) ∂μ) := by
    simp [Real.circleAverage_def,intervalIntegral.integral_of_le Real.two_pi_pos.le,
      circleMap,μ,J,cis]
  simp_rw [e]
  refine ⟨hj.integral_prod_right.const_mul _,?_⟩
  rw [integral_const_mul]
  rw [←integral_integral_swap hj]
  have em (θ : ℝ) : (∫ s : ℂ, J (θ,s)) = ∫ s : ℂ, K s :=
     (rot θ).measurePreserving.integral_comp (rot θ).toHomeomorph.measurableEmbedding _
  simp_rw [em]
  simp [μ,Real.two_pi_pos.le]
  field_simp [Real.pi_ne_zero]

private def wt (z : ℂ) : ℝ := Real.exp (-(Real.pi/4)*‖z‖^2)
private def mass (G : ℂ → ℂ) (z : ℂ) := wt z * ‖G z‖
private def weight (s : ℂ) : ℝ := Real.exp (-(Real.pi/2)*‖s‖^2)

private theorem mass_prod (G : ℂ → ℂ) (z s : ℂ) :
    mass G (z+s)*mass G (z-s) =
      wt z ^ 2 * weight s * ‖G (z+s)*G (z-s)‖ := by
  have h : ‖z+s‖^2+‖z-s‖^2=2*‖z‖^2+2*‖s‖^2 := by
    simpa [mul_add] using parallelogram_law_with_norm ℝ z s
  unfold mass wt weight
  rw [norm_mul]
  have he : Real.exp (-(π/4)*‖z+s‖^2)*Real.exp (-(π/4)*‖z-s‖^2) =
      Real.exp (-(π/4)*‖z‖^2)^2 * Real.exp (-(π/2)*‖s‖^2) := by
    rw [←Real.exp_add,←Real.exp_nat_mul,←Real.exp_add]
    congr 1
    linear_combination -(π/4)*h
  linear_combination ‖G (z+s)‖*‖G (z-s)‖ * he

private theorem weight_integral : (∫ s : ℂ, weight s)=2 := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=ℂ) (b:=Real.pi/2) (by positivity)
  simpa [weight,Complex.finrank_real_complex,Real.pi_ne_zero] using h

private theorem submean (G : ℂ → ℂ) (hg : Differentiable ℂ G) (z s : ℂ) :
    wt z ^ 2 * weight s * ‖G z‖^2 ≤
      Real.circleAverage (fun w : ℂ => mass G (z+w*s)*mass G (z-w*s)) 0 1 := by
  let H (w : ℂ) := G (z+w*s)*G (z-w*s)
  have hD : Differentiable ℂ H := by unfold H; fun_prop
  have hm : Real.circleAverage H 0 1 = H 0 := hD.differentiableOn.diffContOnCl.circleAverage
  have hn := Real.norm_circleAverage_le_circleAverage_norm (f:=H) (c:=0) (R:=1)
  rw [hm] at hn
  have hcmp := mul_le_mul_of_nonneg_left hn (show 0 ≤ wt z^2 * weight s by unfold weight; positivity)
  have eq : Real.circleAverage (fun w : ℂ => mass G (z+w*s)*mass G (z-w*s)) 0 1 =
    (wt z^2 * weight s) * Real.circleAverage (fun w => ‖H w‖) 0 1 := by
    change _ = (wt z^2 * weight s) • Real.circleAverage (fun w => ‖H w‖) 0 1
    rw [← Real.circleAverage_fun_smul]
    apply Real.circleAverage_congr_sphere
    intro w hw
    have hnorm : ‖w‖=1 := by simpa using hw
    simp [mass_prod,weight,H,hnorm,smul_eq_mul]
  rw [eq]
  simpa [H,pow_two] using hcmp

private theorem pair_bound (G : ℂ → ℂ) (hg : Differentiable ℂ G) (h2 : MemLp (mass G) 2)
    (z : ℂ) : 2*mass G z^2 ≤ ∫ s : ℂ, mass G (z+s)*mass G (z-s) := by
  have hgc := hg.continuous
  let K (s : ℂ) := mass G (z+s)*mass G (z-s)
  have hc : Continuous K := by dsimp [K,mass,wt]; fun_prop (disch := assumption)
  have hi : Integrable K :=
    (h2.comp_measurePreserving (measurePreserving_add_left volume z)).integrable_mul
      (h2.comp_measurePreserving (volume.measurePreserving_sub_left z))
  obtain ⟨hri,hr⟩ := rotation_average K hc hi
  have hwi : Integrable weight := by
    by_contra hn
    have := weight_integral
    rw [integral_undef hn] at this
    norm_num at this
  have hl : Integrable (fun s : ℂ => wt z^2*weight s*‖G z‖^2) :=
    (hwi.const_mul _).mul_const _
  have h := integral_mono hl hri (submean G hg z)
  rw [integral_mul_const,integral_const_mul,weight_integral,hr] at h
  change 2*(wt z*‖G z‖)^2 ≤ ∫s,K s
  linarith only [h]

private theorem convolution (m : ℂ → ℝ) (hc : Continuous m) (hm : ∀ z, 0 ≤ m z)
    (hi : Integrable m) :
    Integrable (fun z : ℂ => ∫ s : ℂ, m (z+s)*m (z-s)) ∧
    (∫ z : ℂ, ∫ s : ℂ, m (z+s)*m (z-s)) = (∫ z : ℂ, m z)^2/4 := by
  let J (v : ℂ × ℂ) := m v.2 * m ((2:ℝ) • v.1-v.2)
  have vc (v : ℂ) : (∫ z : ℂ, J (z,v))=m v*((∫ z : ℂ, m z)/4) := by
    change (∫ z : ℂ, m v*m ((2:ℝ) • z-v))=_
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume (fun z : ℂ => m (z-v)) 2
      (hR:=by norm_num),integral_sub_right_eq_self]
    norm_num [Complex.finrank_real_complex,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hj : Integrable J (volume.prod volume) := by
    rw [integrable_prod_iff' (show Continuous J by unfold J; fun_prop).aestronglyMeasurable]
    constructor
    · exact ae_of_all _ fun v => ((integrable_comp_smul_iff volume
        (fun z : ℂ => m (z-v)) (by norm_num : (2:ℝ)≠0)).2
          (((measurePreserving_add_right volume (-v)).integrable_comp hi.1).2 hi)).const_mul (m v)
    · have hb (z v : ℂ) : ‖J (z,v)‖=J (z,v) := Real.norm_of_nonneg (mul_nonneg (hm _) (hm _))
      simp_rw [hb,vc]
      exact hi.mul_const _
  have e (z : ℂ) : (∫ s : ℂ, m (z+s)*m (z-s)) = ∫ s : ℂ, J (z,s) := by
    rw [← integral_add_left_eq_self (fun s : ℂ => J (z,s)) z]
    congr 1; ext s
    dsimp [J]
    congr 2
    ring
  simp_rw [e]
  refine ⟨hj.integral_prod_left,?_⟩
  rw [integral_integral_swap hj]
  simp_rw [vc,integral_mul_const]
  ring

/-- Sharp Fock-space p=1 to p=2 comparison. -/
theorem fock_lower (G : ℂ → ℂ) (hg : Differentiable ℂ G)
    (M : ℂ → ℝ) (hm : ∀ z, M z = Real.exp (-(π/4)*‖z‖^2)*‖G z‖)
    (h1 : Integrable M) (h2 : MemLp M 2) :
    8*(∫ z : ℂ, M z^2) ≤ (∫ z : ℂ, M z)^2 := by
  have eq : M=mass G := funext hm
  subst M
  have hgc := hg.continuous
  have hc : Continuous (mass G) := by unfold mass wt; fun_prop (disch := assumption)
  have hn (z : ℂ) : 0 ≤ mass G z := by unfold mass wt; positivity
  obtain ⟨hci, he⟩ := convolution (mass G) hc hn h1
  have hsq := (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2
  simp only [Real.norm_eq_abs,sq_abs] at hsq
  have h := integral_mono (hsq.const_mul 2) hci (pair_bound G hg h2)
  rw [integral_const_mul,he] at h
  linarith

/-- Complex Bargmann coordinate is position minus imaginary momentum. -/
def phaseCoord : ℂ ≃ᵐ Phase :=
  Complex.conjLIE.toHomeomorph.toMeasurableEquiv.trans Complex.measurableEquivRealProd

theorem phaseCoord_apply (z : ℂ) : phaseCoord z = (z.re,-z.im) := rfl

theorem phaseCoord_preserving : MeasurePreserving phaseCoord volume volume :=
  Complex.volume_preserving_equiv_real_prod.comp Complex.conjLIE.measurePreserving

private def entire (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-(Real.pi:ℂ)*z^2/4) * WignerBargmann.transform f ((Real.pi:ℂ)*z)

private theorem true_mass (f : ℝ → ℂ) (z : ℂ) :
    ‖A f (phaseCoord z)‖ = wt z * ‖entire f z‖ := by
  have hz : ((Real.pi*z.re:ℝ):ℂ)-((Real.pi*(-z.im):ℝ):ℂ)*I = (Real.pi:ℂ)*z := by
    apply Complex.ext <;> simp
  simp only [A,norm_mul,cis_norm,one_mul,phaseCoord_apply,O,WignerBargmann.coherent_overlap,hz,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),entire,Complex.norm_exp,wt]
  rw [←mul_assoc,←Real.exp_add]
  congr 2
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [pow_two]
  ring

/-- Every one-mode L² wavefunction with integrable coherent amplitude obeys the sharp
Gaussian comparison in the project's phase coordinates. -/
theorem coherent_lower (f : ℝ → ℂ) (hf : MemLp f 2) (ha : Integrable (A f)) :
    8*(∫ u : Phase, ‖A f u‖^2) ≤ (∫ u : Phase, ‖A f u‖)^2 := by
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg : MemLp g 2 := hf.ae_eq hfg
  have ht := WignerBargmann.differentiable_transform hm hg
  have he : Differentiable ℂ (entire g) := by unfold entire; fun_prop
  let M (z : ℂ) := ‖A f (phaseCoord z)‖
  have hM (z : ℂ) : M z = wt z * ‖entire g z‖ := by
    rw [← true_mass]
    unfold M A
    rw [O_congr hfg]
  have h := fock_lower (entire g) he M hM
    ((phaseCoord_preserving.integrable_comp ha.norm.1).2 ha.norm)
    ((A_memLp f hf).norm.comp_measurePreserving phaseCoord_preserving)
  have h₁ := phaseCoord_preserving.integral_comp phaseCoord.measurableEmbedding (fun u => ‖A f u‖)
  have h₂ := phaseCoord_preserving.integral_comp phaseCoord.measurableEmbedding (fun u => ‖A f u‖^2)
  simpa only [M,h₁,h₂] using h

/-- On a normalized wavefunction the L¹ mass of the coherent amplitude is at least four. -/
theorem normalized_lower (f : ℝ → ℂ) (hf : MemLp f 2) (ha : Integrable (A f))
    (hn : (∫ x : ℝ, ‖f x‖^2) = 1) : 4 ≤ ∫ u : Phase, ‖A f u‖ := by
  have h := coherent_lower f hf ha
  rw [A_mass f hf,hn] at h
  have hpos : 0 ≤ ∫ u : Phase, ‖A f u‖ := integral_nonneg (fun u => norm_nonneg _)
  nlinarith

end GagatsosWehrl
