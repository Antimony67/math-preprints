import Campaign.WignerHusimiMass
import Campaign.WignerMultiFourierRotation
import Mathlib.Tactic.FunProp

/-! Single-mode coherent parity formula in symmetric-lag coordinates. -/
noncomputable section
open MeasureTheory Complex Filter
open scoped ComplexConjugate
namespace GagatsosCoherentParity
open WignerHusimi

abbrev Phase := ℝ × ℝ
def O (f : ℝ → ℂ) (u : Phase) : ℂ := ∫ x : ℝ, f x * window u.1 u.2 x
def cis (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*I)
def A (f : ℝ → ℂ) (u : Phase) : ℂ := cis (Real.pi*u.1*u.2/2)*O f u

theorem cis_norm (t : ℝ) : ‖cis t‖=1 := Complex.norm_exp_ofReal_mul_I _
theorem cis_mul (u v : ℝ) : cis u * cis v = cis (u+v) := by
  unfold cis
  rw [←Complex.exp_add,Complex.ofReal_add,add_mul]

theorem O_congr {f g : ℝ → ℂ} (he : f =ᵐ[volume] g) (u : Phase) : O f u = O g u :=
  integral_congr_ae (he.mono fun t h => congrArg (· * window u.1 u.2 t) h)

theorem measurable_O (f : ℝ → ℂ) (hf : MemLp f 2) : Measurable (O f) := by
  let g := hf.aestronglyMeasurable.mk f
  have he : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let K (z : Phase×ℝ) := g z.2 * window z.1.1 z.1.2 z.2
  have hm : Measurable K := by
    unfold K window
    apply (hg.comp measurable_snd).mul
    apply Continuous.measurable
    fun_prop
  have eq : O f = O g := funext (O_congr he)
  rw [eq]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem mass_point (f : ℝ → ℂ) (hf : MemLp f 2) (u : Phase) :
    ‖O f u‖^2 = 2*(husimi f u.1 u.2).re := by
  rw [husimi_eq_of_memLp f hf]
  simp [O,jac,Complex.real_smul,-Complex.ofReal_pow]

theorem O_mass (f : ℝ → ℂ) (hf : MemLp f 2) :
    (∫ u : Phase, ‖O f u‖^2) = 2*∫ x : ℝ, ‖f x‖^2 := by
  simp_rw [mass_point f hf,integral_const_mul]
  exact congrArg (2*·) (husimi_mass_of_memLp f hf).2

theorem O_memLp (f : ℝ → ℂ) (hf : MemLp f 2) : MemLp (O f) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (measurable_O f hf).aestronglyMeasurable).2
  simp_rw [mass_point f hf]
  exact (husimi_mass_of_memLp f hf).1.const_mul _

theorem A_memLp (f : ℝ → ℂ) (hf : MemLp f 2) : MemLp (A f) 2 := by
  apply (O_memLp f hf).norm.mono' (AEStronglyMeasurable.mul (f:=fun u : Phase => cis (Real.pi*u.1*u.2/2))
    (by unfold cis; fun_prop) (O_memLp f hf).aestronglyMeasurable)
  exact ae_of_all _ fun u => by simp [cis_norm]

theorem A_mass (f : ℝ → ℂ) (hf : MemLp f 2) :
    (∫ u : Phase, ‖A f u‖^2) = 2*∫ x : ℝ, ‖f x‖^2 := by
  simpa only [A,norm_mul,cis_norm,one_mul] using O_mass f hf

private theorem norm_square {X : Type*} [MeasureSpace X] (v : Lp (α:=X) ℂ 2) :
    ‖v‖^2 = ∫ t, ‖v t‖^2 := by
  have h : inner ℂ v v = ((∫ t, ‖v t‖^2 : ℝ):ℂ) := by
    rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with x
    change v x * (starRingEnd ℂ) (v x) = ((‖v x‖^2:ℝ):ℂ)
    rw [Complex.mul_conj,Complex.sq_norm]
  calc
    _ = (inner ℂ v v).re := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    _ = _ := by rw [h,Complex.ofReal_re]

private abbrev L2R := Lp (α:=ℝ) ℂ 2
private abbrev L2P := Lp (α:=Phase) ℂ 2

private def T (f : L2R) : L2P := (O_memLp f (Lp.memLp f)).toLp (O f)

private theorem coe_T (f : L2R) : (fun u : Phase => T f u) =ᵐ[volume] O f :=
  MemLp.coeFn_toLp _

private theorem T_add (f g : L2R) : T (f+g) = T f + T g := by
  apply Lp.ext
  filter_upwards [coe_T (f+g),Lp.coeFn_add (T f) (T g),coe_T f,coe_T g] with u e h hf hg
  rw [e,h]
  simp only [Pi.add_apply,hf,hg]
  rw [O_congr (Lp.coeFn_add f g)]
  unfold O
  simp_rw [Pi.add_apply,add_mul]
  exact integral_add ((Lp.memLp f).integrable_mul (window_memLp _ _))
    ((Lp.memLp g).integrable_mul (window_memLp _ _))

private theorem T_smul (k : ℂ) (f : L2R) : T (k • f) = k • T f := by
  apply Lp.ext
  filter_upwards [coe_T (k • f), Lp.coeFn_smul k (T f), coe_T f] with u e h hf
  rw [e,h]
  simp only [Pi.smul_apply,smul_eq_mul,hf]
  rw [O_congr (Lp.coeFn_smul k f)]
  simp only [O,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

private theorem T_norm (f : L2R) : ‖T f‖ = Real.sqrt 2 * ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num),norm_square,norm_square]
  have h := O_mass f (Lp.memLp f)
  rw [←h]
  apply integral_congr_ae
  filter_upwards [coe_T f] with u hu
  rw [hu]

private def transformL : L2R →ₗᵢ[ℂ] L2P where
  toFun f := ((Real.sqrt 2 : ℂ)⁻¹) • T f
  map_add' f g := by rw [T_add,smul_add]
  map_smul' k f := by dsimp; rw [T_smul,smul_comm]
  norm_map' f := by
    change ‖((Real.sqrt 2:ℂ)⁻¹) • T f‖ = _
    simp only [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      T_norm,←mul_assoc,inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)),one_mul]

theorem cross_moyal (f g : L2R) :
    (∫ u : Phase, O g u * conj (O f u)) = (2:ℂ)*inner ℂ f g := by
  have e := transformL.inner_map_map f g
  change inner ℂ (((Real.sqrt 2:ℂ)⁻¹) • T f) (((Real.sqrt 2:ℂ)⁻¹) • T g) = _ at e
  rw [inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal] at e
  have hzero : (Real.sqrt 2:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have sq : (Real.sqrt 2:ℂ)^2 = 2 := by norm_cast; norm_num
  have ei : inner ℂ (T f) (T g) = 2*inner ℂ f g := by
    field_simp [hzero] at e
    rwa [sq] at e
  rw [←ei,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coe_T f,coe_T g] with u h₁ h₂
  change _ = T g u * conj (T f u)
  rw [h₁,h₂]

theorem cis_conj (t : ℝ) : conj (cis t) = cis (-t) := by
  unfold cis
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

/-- Reflection of a phase-space point through its center (q,p). -/
def mirror (q p : ℝ) (u : Phase) : Phase := (2*q-u.1,2*p-u.2)

/-- The oscillatory phase expressed using the two endpoints. -/
def twist (u v : Phase) : ℂ := cis (Real.pi*(v.1*u.2-u.1*v.2)/2)

private theorem refl_kernel (f : ℝ → ℂ) (q p a k x : ℝ) :
    WignerMultiFourierRotation.refl q p f (2*q-x) * window a k (2*q-x) =
      cis (2*Real.pi*q*(p-k))*(f x * window (2*q-a) (2*p-k) x) := by
  change (Complex.exp (((-2*Real.pi*inner ℝ (q-(2*q-x)) p : ℝ):ℂ)*I) *
      f ((2:ℝ)*q-(2*q-x))) * _ = _
  rw [sub_sub_cancel]
  have e : Complex.exp (((-2*Real.pi*inner ℝ (q-(2*q-x)) p : ℝ):ℂ)*I) *
      window a k (2*q-x) = cis (2*Real.pi*q*(p-k))*window (2*q-a) (2*p-k) x := by
    unfold window cis
    rw [←Complex.exp_add,←Complex.exp_add]
    congr 1
    simp only [RCLike.inner_apply,conj_trivial,Real.norm_eq_abs,sq_abs]
    push_cast
    ring
  linear_combination f x * e

theorem O_reflect (f : Lp (α:=ℝ) ℂ 2) (q p : ℝ) (u : Phase) :
    O (WignerMultiFourierRotation.U q p f) u =
      cis (2*Real.pi*q*(p-u.2)) * O f (mirror q p u) := by
  rw [O_congr (WignerMultiFourierRotation.coe_U q p f),O,O,← integral_const_mul]
  rw [← integral_sub_left_eq_self
    (fun x : ℝ => WignerMultiFourierRotation.refl q p f x * window u.1 u.2 x) volume (2*q)]
  apply integral_congr_ae
  filter_upwards with x
  exact refl_kernel f q p u.1 u.2 x

private theorem gauge (f : ℝ → ℂ) (q p : ℝ) (u : Phase) :
    O f u * conj (cis (2*Real.pi*q*(p-u.2)) * O f (mirror q p u)) =
      A f u * conj (A f (mirror q p u)) * twist u (mirror q p u) := by
  simp only [A,map_mul,cis_conj,twist]
  have e : cis (-(2*Real.pi*q*(p-u.2))) =
    (cis (Real.pi*u.1*u.2/2) *
      cis (-(Real.pi*(mirror q p u).1*(mirror q p u).2/2))) *
      cis (Real.pi*((mirror q p u).1*u.2-u.1*(mirror q p u).2)/2) := by
    rw [cis_mul,cis_mul]
    apply congrArg cis
    dsimp [mirror]
    ring
  rw [e]
  ring

/-- The ordinary Wigner integral as an integral of two coherent
amplitudes and the exact area phase. No L¹ hypothesis on A is required. -/
theorem coherent_parity (f : ℝ → ℂ) (hf : MemLp f 2) (q p : ℝ) :
    WignerHusimi.wigner f q p = (1/2:ℂ) *
      ∫ u : Phase, A f u * conj (A f (mirror q p u)) * twist u (mirror q p u) := by
  let g := hf.toLp f
  have hf' : (fun x : ℝ => g x) =ᵐ[volume] f := hf.coeFn_toLp
  have mo := cross_moyal (WignerMultiFourierRotation.U q p g) g
  have eq (u : Phase) :
      O g u * conj (O (WignerMultiFourierRotation.U q p g) u) =
        A f u * conj (A f (mirror q p u)) * twist u (mirror q p u) := by
    rw [O_reflect,O_congr hf' u,O_congr hf' (mirror q p u)]
    exact gauge f q p u
  simp_rw [eq] at mo
  rw [← wigner_congr_ae hf',WignerMultiFourierRotation.wigner_inner,mo]
  ring

theorem parity_integrable (f : ℝ → ℂ) (hf : MemLp f 2) (q p : ℝ) :
    Integrable (fun u : Phase => A f u * conj (A f (mirror q p u)) * twist u (mirror q p u)) := by
  have hA := A_memLp f hf
  have mr : MeasurePreserving (mirror q p) volume volume :=
    volume.measurePreserving_sub_left ((2*q,2*p):Phase)
  have h := hA.integrable_mul (hA.comp_measurePreserving mr).star
  apply h.norm.mono' ((h.1).mul (by dsimp [twist,mirror,cis]; fun_prop))
  filter_upwards with u
  simp [twist,cis_norm,Function.comp_apply]

end GagatsosCoherentParity
