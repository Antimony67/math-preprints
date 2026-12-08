import Campaign.GagatsosPacketAssembly
import Campaign.GagatsosProductPhase

/-! Measure-preserving phase reordering and exact normalization between the physical
multimode observables and the symmetric-lag Hilbert-space observables. -/
noncomputable section
namespace GagatsosPacketTransport
open MeasureTheory Complex Finset
open scoped RealInnerProductSpace FourierTransform
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev V (d : ℕ) := GagatsosPacketAssembly.Phase (E d)
def scale : ℝ := Real.sqrt Real.pi
theorem spos : 0<scale := Real.sqrt_pos.mpr Real.pi_pos
theorem ssq : scale^2=Real.pi := Real.sq_sqrt Real.pi_pos.le

def coordinates (d : ℕ) : V d ≃ᵐ GagatsosProductPhase.Phase d :=
  ((MeasurableEquiv.toLp 2 ((E d) × (E d))).symm.trans
    (((MeasurableEquiv.toLp 2 (Fin d→ℝ)).symm).prodCongr ((MeasurableEquiv.toLp 2 (Fin d→ℝ)).symm))).trans
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)).symm

theorem coordinates_apply {d : ℕ} (z : V d) (i : Fin d) :
    coordinates d z i=(z.ofLp.1 i,z.ofLp.2 i) := rfl

theorem coordinates_preserving (d : ℕ) : MeasurePreserving (coordinates d) volume volume := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he : MeasurePreserving e volume volume := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hp : MeasurePreserving (e.prodCongr e) volume volume := he.prod he
  exact ((WithLp.volume_preserving_symm_measurableEquiv_toLp_prod (E d) (E d)).trans hp).trans
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)).symm

def lift {d:ℕ} (f : GagatsosProductPhase.Position d→ℂ) (x:E d) := f (fun i=>scale*x i)
def physicalPoint {d:ℕ} (z:V d) := coordinates d (scale • z)
private theorem point_apply {d:ℕ} (z:V d) (i:Fin d) :
    physicalPoint z i = (scale*z.ofLp.1 i,scale*z.ofLp.2 i) := rfl

private theorem hypot {d:ℕ} {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F:GagatsosProductPhase.Position d→Y) :
    (∫ y:GagatsosProductPhase.Position d,F y) = (scale^d) • ∫ x:E d,F (fun i=>scale*x i) := by
  have pe := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding F
  have sq := Measure.integral_comp_smul_of_nonneg volume (fun x:E d => F x.ofLp) scale (hR:=spos.le)
  rw [finrank_euclideanSpace_fin] at sq
  change (∫ x:E d, F (fun i=>scale*x i))= (scale^d)⁻¹ • ∫x:E d,F x.ofLp at sq
  rw [sq,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ spos.ne'),one_smul]
  exact pe.symm

private theorem trap {d:ℕ} {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F:GagatsosProductPhase.Phase d→Y) :
    (∫y:GagatsosProductPhase.Phase d,F y) = (scale^(d+d)) • ∫x:V d,F (physicalPoint x) := by
  have pe := (coordinates_preserving d).integral_comp (coordinates d).measurableEmbedding F
  have h := Measure.integral_comp_smul_of_nonneg volume (fun x:V d => F (coordinates d x)) scale (hR:=spos.le)
  have dim : Module.finrank ℝ (V d)=d+d := by
    rw [show Module.finrank ℝ (V d)=Module.finrank ℝ ((E d) × (E d)) from
      (WithLp.linearEquiv 2 ℝ ((E d) × (E d))).finrank_eq,Module.finrank_prod,finrank_euclideanSpace_fin]
  simp only [physicalPoint,dim] at h ⊢
  rw [h,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ spos.ne'),one_smul]
  exact pe.symm

private theorem lag_scaled {d : ℕ} (f g : GagatsosProductPhase.Position d→ℂ) (z:V d) (x:E d) :
    GagatsosProductPhase.lag f g (physicalPoint z) (fun i => scale*x i) =
       Complex.exp (((-2*Real.pi*⟪x,z.ofLp.2⟫:ℝ):ℂ)*I) *
       (lift f (z.ofLp.1+x)*star (lift g (z.ofLp.1-x))) := by
  have e (i:Fin d) : scale*(z.ofLp.1+x) i = scale*z.ofLp.1 i+scale*x i := by simp [mul_add]
  have b (i:Fin d) : scale*(z.ofLp.1-x) i = scale*z.ofLp.1 i-scale*x i := by simp [mul_sub]
  unfold GagatsosProductPhase.lag lift
  simp only [point_apply,e,b]
  rw [←Complex.exp_sum,mul_comm]
  congr 2
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,←Finset.sum_mul,Finset.mul_sum,Complex.ofReal_sum]
  apply congrArg (·*I)
  apply sum_congr rfl; intro i _
  push_cast
  have h : (scale:ℂ)^2=(Real.pi:ℂ) := by exact_mod_cast ssq
  linear_combination (-2:ℂ)*z.ofLp.2 i*x i*h

private theorem window_scaled {d:ℕ} (f : GagatsosProductPhase.Position d→ℂ) (z:V d) (x:E d) :
    GagatsosProductPhase.window f (physicalPoint z) (fun i=>scale*x i) = lift f x*WignerHusimi.window z.ofLp.1 z.ofLp.2 x := by
  unfold GagatsosProductPhase.window lift WignerHusimi.window
  simp only [point_apply]
  rw [←Complex.exp_sum]
  congr 2
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,
    Finset.mul_sum,Complex.ofReal_div,Complex.ofReal_sum,Finset.sum_div,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply sum_congr rfl; intro i _
  push_cast
  have h : (scale:ℂ)^2=(Real.pi:ℂ) := by exact_mod_cast ssq
  linear_combination (-((x i:ℂ)-z.ofLp.1 i)^2/2-I*(z.ofLp.2 i)*x i)*h

theorem cross_scaled {d:ℕ} (f g : GagatsosProductPhase.Position d→ℂ) (z:V d) :
    GagatsosProductPhase.cross f g (physicalPoint z) = ((scale⁻¹:ℝ):ℂ)^d * GagatsosPacketAssembly.crossField (lift f) (lift g) z := by
  unfold GagatsosProductPhase.cross GagatsosPacketAssembly.crossField WignerPostselection.cross
  rw [hypot _,Real.fourier_eq']
  simp_rw [lag_scaled]
  rw [Complex.real_smul,←mul_assoc]
  congr 1
  push_cast
  rw [←mul_pow]
  congr 1
  have h : (scale:ℂ)^2=(Real.pi:ℂ) := by exact_mod_cast ssq
  have nz : (scale:ℂ) ≠ 0 := by exact_mod_cast spos.ne'
  field_simp
  linear_combination h

theorem coherent_scaled {d:ℕ} (f : GagatsosProductPhase.Position d→ℂ) (z:V d) :
    GagatsosProductPhase.coherent f (physicalPoint z) =
      (((scale/Real.sqrt (2*Real.pi*Real.sqrt Real.pi):ℝ):ℂ)^d) * GagatsosPacketAssembly.overlap (lift f) z := by
  unfold GagatsosProductPhase.coherent GagatsosPacketAssembly.overlap
  rw [hypot _]
  simp_rw [window_scaled]
  rw [Complex.real_smul,←mul_assoc]
  congr 1
  push_cast
  rw [←mul_pow]; congr 1; ring

def gain : ℝ := scale/Real.sqrt (2*Real.pi*Real.sqrt Real.pi)
theorem gain_pos : 0<gain := div_pos spos (Real.sqrt_pos.mpr (by positivity))

theorem cross_L1 {d:ℕ} (f g:GagatsosProductPhase.Position d→ℂ) :
    (∫z,‖GagatsosProductPhase.cross f g z‖) = scale^d *
      ∫z:V d,‖GagatsosPacketAssembly.crossField (lift f) (lift g) z‖ := by
  rw [trap (fun z=>‖GagatsosProductPhase.cross f g z‖)]
  simp_rw [cross_scaled,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr spos.le),integral_const_mul,smul_eq_mul]
  rw [←mul_assoc,pow_add,inv_pow]
  field_simp [spos.ne']

theorem coherent_L1 {d:ℕ} (f:GagatsosProductPhase.Position d→ℂ) :
    (∫z,‖GagatsosProductPhase.coherent f z‖) = (scale^(d+d)*gain^d) *
      ∫z:V d,‖GagatsosPacketAssembly.overlap (lift f) z‖ := by
  rw [trap (fun z=>‖GagatsosProductPhase.coherent f z‖)]
  simp only [coherent_scaled,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,smul_eq_mul]
  change _*(∫ z:V d, |gain|^d*‖GagatsosPacketAssembly.overlap (lift f) z‖)=_
  rw [abs_of_pos gain_pos,integral_const_mul,mul_assoc]

theorem area_transport {d:ℕ} (f:GagatsosProductPhase.Position d→ℂ) :
    GagatsosProductPhase.area f = (scale/16)^d*(∫z:V d,‖GagatsosPacketAssembly.overlap (lift f) z‖)^2 := by
  unfold GagatsosProductPhase.area GagatsosProductPhase.Q
  simp only [Real.sqrt_sq (norm_nonneg _),coherent_L1,pow_add,mul_pow]
  have k : ((scale*scale*gain)^2)/(8*Real.pi) = scale/16 := by
    have e : Real.sqrt (2*Real.pi*Real.sqrt Real.pi)^2 = 2*Real.pi*Real.sqrt Real.pi :=
      Real.sq_sqrt (by positivity)
    dsimp [gain]
    rw [mul_pow,div_pow,e,←ssq,Real.sqrt_sq spos.le]
    change (scale*scale)^2*(scale^2/(2*scale^2*scale))/(8*scale^2) = scale/16
    field_simp [spos.ne']; ring
  rw [←k]
  simp only [div_eq_mul_inv,mul_pow,inv_pow]
  ring

private theorem integral_physicalPoint {d:ℕ} {F : GagatsosProductPhase.Phase d→ℂ}
    (hi : Integrable F) : Integrable (fun z:V d => F (physicalPoint z)) :=
  ((coordinates_preserving d).integrable_comp hi.1).2 hi |>.comp_smul spos.ne'

theorem cross_integrable {d:ℕ} (f g:GagatsosProductPhase.Position d→ℂ)
    (hf : Integrable (GagatsosProductPhase.cross f g)) :
    Integrable (GagatsosPacketAssembly.crossField (lift f) (lift g)) := by
  have h := integral_physicalPoint (F:=GagatsosProductPhase.cross f g) hf
  simp_rw [cross_scaled] at h
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by exact_mod_cast pow_ne_zero d (inv_ne_zero spos.ne') :
    ((scale⁻¹:ℝ):ℂ)^d≠0)) _).mp h

theorem coherent_integrable {d:ℕ} (f:GagatsosProductPhase.Position d→ℂ)
    (hf : Integrable (GagatsosProductPhase.coherent f)) :
    Integrable (GagatsosPacketAssembly.overlap (lift f)) := by
  have h := integral_physicalPoint (F:=GagatsosProductPhase.coherent f) hf
  simp_rw [coherent_scaled] at h
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by exact_mod_cast pow_ne_zero d gain_pos.ne' :
    (gain:ℂ)^d≠0)) _).mp h

theorem lift_memLp {d:ℕ} {f:GagatsosProductPhase.Position d→ℂ} (h : MemLp f 2) :
    MemLp (lift f) 2 := by
  have g := h.comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin d))
  have meas := g.aestronglyMeasurable.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul (volume : Measure (E d)) spos.ne')
  apply (memLp_two_iff_integrable_sq_norm meas).2
  exact ((memLp_two_iff_integrable_sq_norm g.aestronglyMeasurable).1 g).comp_smul spos.ne'

end GagatsosPacketTransport
