import Campaign.WignerHusimiMass
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The Fourier quarter-turn for actual finite-dimensional Wigner integrals and
Mathlib's unitary Fourier transform on L². -/

noncomputable section
open MeasureTheory Complex Filter
open scoped FourierTransform SchwartzMap ComplexConjugate RealInnerProductSpace
namespace WignerMultiFourierRotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private abbrev L2C (V : Type*) [MeasureSpace V] := Lp (α := V) ℂ 2

private def ph (x : ℝ) : ℂ := Complex.exp (((-2*Real.pi*x : ℝ):ℂ)*I)

private theorem ph_mul (x y : ℝ) : ph x * ph y = ph (x+y) := by
  unfold ph
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem phase_eq (t p : E) : WignerHusimi.phase t p = ph ⟪t,p⟫ := rfl

private theorem ph_norm (x : ℝ) : ‖ph x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def refl (q p : E) (f : E → ℂ) (x : E) : ℂ :=
  ph ⟪q-x,p⟫ * f ((2:ℝ) • q-x)

private theorem refl_ae {f g : E → ℂ} (h : f =ᵐ[volume] g) (q p : E) :
    refl q p f =ᵐ[volume] refl q p g := by
  filter_upwards [(volume.measurePreserving_sub_left ((2:ℝ) • q)).quasiMeasurePreserving.ae h] with x hx
  exact congrArg (ph ⟪q-x,p⟫ * ·) hx

private theorem refl_mem {f : E → ℂ} (hf : MemLp f 2) (q p : E) : MemLp (refl q p f) 2 := by
  have h := hf.comp_measurePreserving (volume.measurePreserving_sub_left ((2:ℝ) • q))
  refine h.norm.mono' (AEStronglyMeasurable.mul (f := fun x : E => ph ⟪q-x,p⟫)
    (by unfold ph; fun_prop) h.aestronglyMeasurable) ?_
  filter_upwards with x
  simp [refl, ph_norm]

private theorem refl_integrable {f : E → ℂ} (hf : Integrable f) (q p : E) :
    Integrable (refl q p f) := by
  have h := ((volume.measurePreserving_sub_left ((2:ℝ) • q)).integrable_comp hf.1).2 hf
  refine h.norm.mono' (AEStronglyMeasurable.mul (f := fun x : E => ph ⟪q-x,p⟫)
    (by unfold ph; fun_prop) h.1) ?_
  filter_upwards with x
  simp [refl, ph_norm]

def U (q p : E) (f : L2C E) : L2C E := (refl_mem (Lp.memLp f) q p).toLp _

theorem coe_U (q p : E) (f : L2C E) :
    (fun x : E => U q p f x) =ᵐ[volume] refl q p f := MemLp.coeFn_toLp _

private theorem U_sub (q p : E) (f g : L2C E) :
    U q p (f-g) = U q p f - U q p g := by
  apply Lp.ext
  filter_upwards [coe_U q p (f-g),refl_ae (Lp.coeFn_sub f g) q p,
    Lp.coeFn_sub (U q p f) (U q p g),coe_U q p f,coe_U q p g] with x h₀ h₁ h₂ h₃ h₄
  rw [h₀,h₁,h₂]
  simp only [Pi.sub_apply,h₃,h₄,refl,mul_sub]

theorem U_norm (q p : E) (f : L2C E) : ‖U q p f‖ = ‖f‖ := by
  rw [U,Lp.norm_toLp,Lp.norm_def]
  congr 1
  have h := (Lp.memLp f).comp_measurePreserving (volume.measurePreserving_sub_left ((2:ℝ) • q))
  calc
    _ = eLpNorm ((fun x : E => f x) ∘ (fun x => (2:ℝ) • q-x)) 2 volume :=
      eLpNorm_congr_norm_ae (refl_mem (Lp.memLp f) q p).aestronglyMeasurable h.aestronglyMeasurable
        (.of_forall (fun x => by simp [refl,ph_norm]))
    _ = _ := eLpNorm_comp_measurePreserving (Lp.memLp f).aestronglyMeasurable (volume.measurePreserving_sub_left _)

theorem continuous_U (q p : E) : Continuous (U q p) := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro f g
  rw [dist_eq_norm,dist_eq_norm,← U_sub,U_norm]

private theorem integral_fourier (f : E → ℂ) (p : E) :
    𝓕 f p = ∫ t : E, ph ⟪t,p⟫ * f t := by
  rw [show 𝓕 f p = ∫ t : E, WignerHusimi.phase t p * f t from Real.fourier_eq' f p]
  simp_rw [phase_eq]

private theorem fourier_refl (f : E → ℂ) (q p ξ : E) :
    𝓕 (refl q p f) ξ = refl ((1/2:ℝ) • p) ((-2:ℝ) • q) (𝓕 f) ξ := by
  rw [integral_fourier,refl,integral_fourier,← integral_const_mul]
  let T (x : E) := ph ⟪x,ξ⟫ * refl q p f x
  have hT : (∫ x : E, T ((2:ℝ) • q-x)) = ∫ x : E, T x := integral_sub_left_eq_self T volume ((2:ℝ) • q)
  change (∫ x : E, T x) = _
  rw [← hT]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [T,refl]
  simp only [sub_sub_cancel]
  rw [← mul_assoc,← mul_assoc,ph_mul,ph_mul]
  congr 2
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    smul_smul]
  rw [real_inner_comm ξ q,real_inner_comm p q]
  ring

private theorem U_toLp {f : E → ℂ} (hf : MemLp f 2) (q p : E) :
    U q p (hf.toLp f) = (refl_mem hf q p).toLp (refl q p f) := by
  exact Lp.ext ((coe_U q p _).trans
    ((refl_ae hf.coeFn_toLp q p).trans (refl_mem hf q p).coeFn_toLp.symm))

private theorem fourier_U_integrable {f : E → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) (q p : E) :
    𝓕 (U q p (h₂.toLp f)) = U ((1/2:ℝ) • p) ((-2:ℝ) • q) (𝓕 (h₂.toLp f)) := by
  rw [U_toLp]
  apply Lp.ext
  have h := WignerHusimi.fourier_ae_hilbert (refl q p f) (refl_integrable h₁ q p) (refl_mem h₂ q p)
  have h' := refl_ae (WignerHusimi.fourier_ae_hilbert f h₁ h₂) ((1/2:ℝ) • p) ((-2:ℝ) • q)
  filter_upwards [h,coe_U ((1/2:ℝ) • p) ((-2:ℝ) • q) (𝓕 (h₂.toLp f)),h'] with ξ h₀ h₁ h₂
  exact h₀.trans ((fourier_refl f q p ξ).trans (h₁.trans h₂).symm)

theorem fourier_U (f : L2C E) (q p : E) : 𝓕 (U q p f) = U ((1/2:ℝ) • p) ((-2:ℝ) • q) (𝓕 f) := by
  apply DenseRange.induction_on (p := fun g : L2C E => 𝓕 (U q p g) = U ((1/2:ℝ) • p) ((-2:ℝ) • q) (𝓕 g))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
  · exact isClosed_eq ((Lp.fourierTransformₗᵢ E ℂ).continuous.comp (continuous_U q p))
      ((continuous_U ((1/2:ℝ) • p) ((-2:ℝ) • q)).comp (Lp.fourierTransformₗᵢ E ℂ).continuous)
  · intro φ
    exact fourier_U_integrable φ.integrable (φ.memLp 2 volume) q p

private theorem ph_conj (y : ℝ) : conj (ph y) = ph (-y) := by
  unfold ph
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem wigner_inner (f : L2C E) (q p : E) :
    WignerHusimi.wigner (fun x => f x) q p = inner ℂ (U q p f) f := by
  rw [WignerHusimi.wigner,integral_fourier,MeasureTheory.L2.inner_def]
  let H (x : E) := f x * conj (refl q p f x)
  have hh : (∫ x : E, inner ℂ (U q p f x) (f x)) = ∫ x : E, H x := by
    apply integral_congr_ae
    filter_upwards [coe_U q p f] with x hx
    change f x * conj (U q p f x) = _
    rw [hx]
  rw [hh,← integral_add_left_eq_self H q]
  apply integral_congr_ae
  filter_upwards with t
  simp only [H,refl,map_mul,ph_conj,Complex.star_def]
  rw [show q-(q+t) = -t by abel,inner_neg_left,neg_neg,
    show (2:ℝ) • q-(q+t) = q-t by rw [two_smul]; abel]
  ring

/-- The exact Fourier quarter-turn in symmetric-lag coordinates, for the
unitary Fourier transform of an arbitrary L² equivalence class. -/
theorem wigner_fourier_L2 (f : Lp (α := E) ℂ 2) (q p : E) :
    WignerHusimi.wigner (fun t => (𝓕 f : Lp (α := E) ℂ 2) t) q p =
    WignerHusimi.wigner (fun t => f t) ((-1/2:ℝ) • p) ((2:ℝ) • q) := by
  rw [wigner_inner,wigner_inner]
  have h := fourier_U f ((-1/2:ℝ) • p) ((2:ℝ) • q)
  norm_num [smul_smul] at h
  rw [← h,Lp.inner_fourier_eq]
  norm_num

theorem wigner_fourier_rep {f : E → ℂ} (hf : MemLp f 2) (q p : E) :
    WignerHusimi.wigner (fun t => (𝓕 (hf.toLp f) : Lp (α := E) ℂ 2) t) q p =
    WignerHusimi.wigner f ((-1/2:ℝ) • p) ((2:ℝ) • q) :=
  (wigner_fourier_L2 _ _ _).trans (WignerHusimi.wigner_congr_ae hf.coeFn_toLp _ _)

/-- An enclosure of the strictly negative locus persists under the quarter
turn, with at most a factor two in the coordinatewise radius. -/
theorem bounded_negative_fourier {f : E → ℂ} (hf : MemLp f 2)
    (hb : Bornology.IsBounded {z : E × E | (WignerHusimi.wigner f z.1 z.2).re < 0}) :
    Bornology.IsBounded {z : E × E | (WignerHusimi.wigner
      (fun t => (𝓕 (hf.toLp f) : Lp (α := E) ℂ 2) t) z.1 z.2).re < 0} := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hb
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨2*max 0 R,?_⟩
  rintro ⟨q,p⟩ h
  have H := hR (((-1/2:ℝ) • p,(2:ℝ) • q) : E × E)
    (by simpa only [Set.mem_ofPred_eq,wigner_fourier_rep hf] using h)
  change max ‖q‖ ‖p‖ ≤ 2*max 0 R
  change max ‖(-1/2:ℝ) • p‖ ‖(2:ℝ) • q‖ ≤ R at H
  simp only [norm_smul,max_le_iff] at H
  norm_num at H
  have hRm := le_max_right (0:ℝ) R
  have h0 := le_max_left (0:ℝ) R
  apply max_le <;> linarith [H.1,H.2]

#print axioms wigner_fourier_rep
#print axioms bounded_negative_fourier
end WignerMultiFourierRotation
