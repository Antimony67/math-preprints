import Campaign.GagatsosDiluteFour

/-! Tensoring a physical state with a genuine vacuum preserves its Wigner variation,
its sharp Husimi area, and its L² distance to the corresponding multimode vacuum. -/
noncomputable section
namespace GagatsosDiluteModes
open MeasureTheory Complex Finset GagatsosProductPhase
variable {d:ℕ}

private def split {X:Type*} [MeasurableSpace X] (d:ℕ) :
    (Fin (d+1)→X) ≃ᵐ X × (Fin d→X) :=
  MeasurableEquiv.piFinSuccAbove (fun _:Fin (d+1)=>X) 0

private theorem split_apply {X:Type*} [MeasurableSpace X] (x:Fin (d+1)→X) :
    split d x = (x 0,fun i=>x i.succ) := by
  change (x 0, fun j=> x ((0:Fin (d+1)).succAbove j))=_
  simp

private theorem split_pres {X:Type*} [MeasureSpace X] [SigmaFinite (volume:Measure X)] :
    MeasurePreserving (split (X:=X) d) volume volume :=
  volume_preserving_piFinSuccAbove (fun _:Fin (d+1)=>X) 0

private theorem mul_tail {X K:Type*} [MeasureSpace X] [SigmaFinite (volume:Measure X)]
    [RCLike K] (f:X→K) (g:(Fin d→X)→K) :
    (∫x:Fin (d+1)→X,f (x 0)*g (fun i=>x i.succ)) = (∫x:X,f x)*(∫x:Fin d→X,g x) := by
  have e := split_pres.integral_comp (split (X:=X) d).measurableEmbedding
    (fun v : X × (Fin d→X) => f v.1*g v.2)
  simp_rw [split_apply] at e
  exact e.trans (integral_prod_mul f g)

private theorem tail_int {X K:Type*} [MeasureSpace X] [SigmaFinite (volume:Measure X)]
    [RCLike K] {f:X→K} {g:(Fin d→X)→K} (af:Integrable f) (ag:Integrable g) :
    Integrable (fun x:Fin (d+1)→X => f (x 0)*g (fun i=>x i.succ)) := by
  have h := (split_pres.integrable_comp_emb (split (X:=X) d).measurableEmbedding).2 (af.mul_prod ag)
  simpa only [Function.comp_def,split_apply] using h

def appendVac (f:Position d→ℂ) (x:Position (d+1)) :=
  GagatsosGaussianPackets.packet 1 (x 0)*f (fun i => x i.succ)

theorem vacuum_succ (x:Position (d+1)) :
    GagatsosFourMode.broad (d+1) 1 x=appendVac (GagatsosFourMode.broad d 1) x := by
  simp [GagatsosFourMode.broad,productState,appendVac,Fin.prod_univ_succ]

theorem append_mass (f:Position d→ℂ) :
    (∫x:Position (d+1), ‖appendVac f x‖^2)=∫x:Position d, ‖f x‖^2 := by
  simp only [appendVac,norm_mul,mul_pow]
  rw [mul_tail (fun u:ℝ=>‖GagatsosGaussianPackets.packet 1 u‖^2) (fun x:Position d=>‖f x‖^2),
    GagatsosGaussianPackets.packet_mass 1 (by norm_num),one_mul]

theorem append_dist (f:Position d→ℂ) :
    (∫x:Position (d+1), ‖appendVac f x-GagatsosFourMode.broad (d+1) 1 x‖^2)=
    ∫x:Position d, ‖f x-GagatsosFourMode.broad d 1 x‖^2 := by
  simp_rw [vacuum_succ,appendVac,←mul_sub,norm_mul,mul_pow]
  rw [mul_tail (fun u:ℝ=>‖GagatsosGaussianPackets.packet 1 u‖^2) (fun x:Position d=> ‖f x-GagatsosFourMode.broad d 1 x‖^2),
    GagatsosGaussianPackets.packet_mass 1 (by norm_num),one_mul]

theorem append_mem {f:Position d→ℂ} (h:MemLp f 2) : MemLp (appendVac f) 2 := by
  have v := GagatsosGaussianPackets.packet_memLp 1 (by norm_num)
  have hme : AEStronglyMeasurable
      (fun p:ℝ × Position d => GagatsosGaussianPackets.packet 1 p.1*f p.2) volume :=
    v.aestronglyMeasurable.comp_fst.mul h.aestronglyMeasurable.comp_snd
  have cp := hme.comp_measurePreserving (split_pres (d:=d) (X:=ℝ))
  have m : AEStronglyMeasurable (appendVac f) volume := by
    change AEStronglyMeasurable (fun x:Position (d+1) => GagatsosGaussianPackets.packet 1 (x 0)*f (fun i=>x i.succ)) volume
    simpa only [Function.comp_def,split_apply] using cp
  apply (memLp_two_iff_integrable_sq_norm m).2
  simp only [appendVac,norm_mul,mul_pow]
  exact tail_int ((memLp_two_iff_integrable_sq_norm v.aestronglyMeasurable).1 v)
    ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h)

theorem append_cross (f g:Position d→ℂ) (z:Phase (d+1)) :
    cross (appendVac f) (appendVac g) z =
      GagatsosGaussianPackets.cross (GagatsosGaussianPackets.packet 1) (GagatsosGaussianPackets.packet 1)
        (z 0).1 (z 0).2 * cross f g (fun i=> z i.succ) := by
  let v := GagatsosGaussianPackets.packet 1
  have eq (x:Position (d+1)) : lag (appendVac f) (appendVac g) z x =
      lagKernel v v (z 0) (x 0)*lag f g (fun i=> z i.succ) (fun i=>x i.succ) := by
    simp only [lag,appendVac,lagKernel,star_mul',Fin.prod_univ_succ,v]
    ring
  unfold cross
  rw [funext eq,mul_tail (lagKernel v v (z 0)) (lag f g (fun i=>z i.succ))]
  change ((1:ℂ)/Real.pi)^(d+1)*_ = (1/(Real.pi:ℂ)*(∫u:ℝ,lagKernel v v (z 0) u))*_
  rw [pow_succ]; ring

theorem append_coherent (f:Position d→ℂ) (z:Phase (d+1)) :
    coherent (appendVac f) z = oneCoherent (GagatsosGaussianPackets.packet 1) (z 0) *
       coherent f (fun i=>z i.succ) := by
  let v := GagatsosGaussianPackets.packet 1
  have eq (x:Position (d+1)) : window (appendVac f) z x =
     probeKernel v (z 0) (x 0)*window f (fun i=>z i.succ) (fun i=>x i.succ) := by
    simp only [window,appendVac,probeKernel,v,Fin.prod_univ_succ]
    ring
  unfold coherent
  rw [funext eq,mul_tail (probeKernel v (z 0)) (window f (fun i=>z i.succ))]
  change _ = ((Real.sqrt (2*Real.pi*Real.sqrt Real.pi):ℂ)⁻¹*(∫t:ℝ,probeKernel v (z 0) t))*_
  rw [pow_succ]; ring

private abbrev v := GagatsosGaussianPackets.packet 1
private def cw (z:ℝ×ℝ) := ‖GagatsosGaussianPackets.cross v v z.1 z.2‖
private def cq (z:ℝ×ℝ) := ‖oneCoherent v z‖

private theorem massW : (∫z:ℝ×ℝ,cw z)=1 :=
  GagatsosGaussianPackets.wigner_mass 1 (by norm_num)
private theorem massQ : (∫z:ℝ×ℝ,cq z) = Real.sqrt (8*Real.pi) := by
  simp_rw [cq,norm_oneCoherent]
  rw [GagatsosGaussianPackets.husimi_mass 1 (by norm_num)]
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  norm_num; ring

private theorem wform (f:Position d→ℂ) (x:Phase (d+1)) :
    ‖wigner (appendVac f) x‖ = cw (x 0)*‖wigner f (fun i=>x i.succ)‖ := by
  simp only [wigner,append_cross,norm_mul,cw,v]
private theorem qform (f:Position d→ℂ) (x:Phase (d+1)) :
    Real.sqrt (Q (appendVac f) x) = cq (x 0)*Real.sqrt (Q f (fun i=>x i.succ)) := by
  simp only [Q,Real.sqrt_sq (norm_nonneg _),append_coherent,norm_mul,cq,v]
  rw [Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

theorem append_wigner_mass (f:Position d→ℂ) :
    (∫z:Phase (d+1),‖wigner (appendVac f) z‖)=∫z:Phase d, ‖wigner f z‖ := by
  simp_rw [wform,mul_tail cw (fun z:Phase d => ‖wigner f z‖),massW,one_mul]

theorem append_area (f:Position d→ℂ) : area (appendVac f)=area f := by
  unfold area
  simp_rw [qform,mul_tail cq (fun z:Phase d => Real.sqrt (Q f z)),massQ]
  rw [mul_pow,Real.sq_sqrt (by positivity),pow_succ]
  field_simp
  rw [pow_succ]; ring

/-- Every L² neighborhood permits arbitrarily high physical Wigner variation while
still violating the proposed multiplier, in each dimension d ≥ 4. -/
theorem near_vacuum_unbounded (d:ℕ) (hd : 4≤d) (ε M:ℝ) (hε:0<ε) :
    ∃g:Position d→ℂ, MemLp g 2 ∧ (∫x,‖g x‖^2)=1 ∧
      (∫x,‖g x-GagatsosFourMode.broad d 1 x‖^2)<ε^2 ∧
      Integrable (fun z:Phase d=>‖wigner g z‖) ∧ Integrable (fun z:Phase d=>Real.sqrt (Q g z)) ∧
      M < ∫z:Phase d,‖wigner g z‖ ∧ area g < ∫z:Phase d,‖wigner g z‖ := by
  induction d, hd using Nat.le_induction with
  | base => exact GagatsosDiluteFour.near_vacuum_unbounded ε M hε
  | succ d _ ih =>
    obtain ⟨f,hf,he,dist,hw,hq,big,gap⟩ := ih
    refine ⟨appendVac f,append_mem hf,(append_mass f).trans he,(append_dist f).trans_lt dist,?_,?_,?_,?_⟩
    · simp_rw [wform]
      exact tail_int (Integrable.of_integral_ne_zero (massW.trans_ne one_ne_zero)) hw
    · simp_rw [qform]
      exact tail_int (Integrable.of_integral_ne_zero (massQ.trans_ne (Real.sqrt_pos.mpr (by positivity)).ne')) hq
    · rw [append_wigner_mass]; exact big
    · rw [append_area,append_wigner_mass]; exact gap

end GagatsosDiluteModes
