import Campaign.WignerNegativityL1
import Campaign.WignerLogTail
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! A continuous exponentially decaying representative for any pure L² state
on a finite-dimensional real inner-product space with bounded Wigner negativity. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology RealInnerProductSpace FourierTransform ComplexOrder
namespace WignerMultiDecay
open WignerHusimi WignerLogTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem extend_tail_on {f : E → ℂ} {s : Set E} {K L : ℝ} {a : E}
    (hK : ∀ t, ‖f t‖ ≤ K) (hL : 0<L)
    (h : ∀ t ∈ s, L ≤ dist t a → ‖f t‖ ≤ ‖f a‖*Real.exp (-Real.log 2*dist t a/L)) :
    ∃ M d : ℝ, 0≤M ∧ 0<d ∧ ∀ t ∈ s, ‖f t‖ ≤ M*Real.exp (-d*‖t‖) := by
  let d := Real.log 2/L
  have hd : 0<d := div_pos (Real.log_pos (by norm_num)) hL
  let M := K*Real.exp (d*(‖a‖+L))
  have hK0 := (norm_nonneg (f a)).trans (hK a)
  refine ⟨M,d,mul_nonneg hK0 (Real.exp_pos _).le,hd,?_⟩
  intro t ht
  have distbound : ‖t‖ ≤ dist t a + ‖a‖ := by
    simpa [dist_eq_norm] using (dist_triangle t a 0)
  have hm : M*Real.exp (-d*‖t‖) = K*Real.exp (d*(‖a‖+L)-d*‖t‖) := by
    dsimp [M]; rw [mul_assoc,←Real.exp_add]; ring_nf
  rw [hm]
  by_cases far : L≤dist t a
  · apply (h t ht far).trans
    apply mul_le_mul (hK a) _ (Real.exp_pos _).le hK0
    apply Real.exp_le_exp.mpr
    rw [show -Real.log 2*dist t a/L = -d*dist t a by dsimp [d]; ring]
    nlinarith only [mul_le_mul_of_nonneg_left distbound hd.le,mul_pos hd hL]
  · have h0 : 0≤d*(‖a‖+L)-d*‖t‖ := by
      have := (not_le.mp far).le
      nlinarith only [mul_le_mul_of_nonneg_left distbound hd.le,mul_le_mul_of_nonneg_left this hd.le]
    exact (hK t).trans (le_mul_of_one_le_right hK0 (Real.one_le_exp_iff.mpr h0))

/-- Finitely many coordinate halfspaces cover the exterior of a ball.
Their exponential rates admit one positive lower bound. -/
theorem exponential_bound {f : E → ℂ} (hf : Continuous f) (h₂ : MemLp f 2)
    (ht : Tendsto f (cocompact E) (𝓝 0))
    (hi : Integrable (fun z : E × E => wigner f z.1 z.2) (volume.prod volume))
    (R : ℝ) (pos : ∀ q : E, R < ‖q‖ → ∀ᵐ p ∂volume, 0 ≤ wigner f q p) :
    ∃ M d : ℝ, 0≤M ∧ 0<d ∧ ∀ t, ‖f t‖ ≤ M*Real.exp (-d*‖t‖) := by
  classical
  let F : ZeroAtInftyContinuousMap E ℂ := ⟨⟨f,hf⟩,ht⟩
  obtain ⟨K,hK⟩ := isBounded_iff_forall_norm_le.mp F.isBounded_range
  have hk (t : E) : ‖f t‖ ≤ K := hK _ ⟨t,rfl⟩
  have hk0 := (norm_nonneg (f 0)).trans (hk 0)
  have ht' : Tendsto (fun x => ‖f x‖) (cocompact E) (𝓝 0) := by simpa using ht.norm
  let I := Fin (Module.finrank ℝ E)
  let B := stdOrthonormalBasis ℝ E
  have : NeZero (Module.finrank ℝ E) := ⟨(Module.finrank_pos (R:=ℝ) (M:=E)).ne'⟩
  let v (j : I × Bool) : E := if j.2 then B j.1 else -(B j.1)
  have unit (j : I × Bool) : ‖v j‖ = 1 := by cases j with
    | mk i b => cases b <;> simp [v,B.norm_eq_one]
  have local_bound (j : I × Bool) : ∃ M d : ℝ, 0≤M ∧ 0<d ∧
      ∀ t : E, R < ⟪v j,t⟫ → ‖f t‖ ≤ M*Real.exp (-d*‖t‖) := by
    let s := {x : E | R < ⟪v j,x⟫}
    have cv : Convex ℝ s := convex_halfSpace_gt (innerSL ℝ (v j)).toLinearMap.isLinear _
    have op : IsOpen s := isOpen_lt continuous_const (by fun_prop)
    by_cases hn : ∃ a ∈ s, f a ≠ 0
    · obtain ⟨a,ha,hn⟩ := hn
      have hp (q : E) (hq : q ∈ s) : ∀ᵐ p ∂volume, 0 ≤ 𝓕 (correlation f q) p := by
        apply pos
        exact hq.trans_le (by simpa [unit] using real_inner_le_norm (v j) q)
      obtain ⟨L,hL,hdec⟩ := exponential_tail_of_wigner_nonnegative cv op f hf h₂ ht' hi hp ha hn
      exact extend_tail_on hk hL hdec
    · refine ⟨0,1,le_rfl,zero_lt_one,?_⟩
      intro t ht
      have hz : f t = 0 := by by_contra h; exact hn ⟨t,ht,h⟩
      simp [hz]
  choose M d hM hd hbound using local_bound
  let δ := ⨅ j, d j
  let A := ⨆ j, M j
  obtain ⟨j,hj⟩ := exists_eq_ciInf_of_finite (f := d)
  have hδ : 0<δ := by change 0 < ⨅ i, d i; rw [← hj]; exact hd j
  let L := Real.sqrt (Module.finrank ℝ E)*R
  let D := max A (K*Real.exp (δ*L))
  refine ⟨D,δ,(mul_nonneg hk0 (Real.exp_pos _).le).trans (le_max_right _ _),hδ,?_⟩
  intro t
  by_cases he : ∃ j, R < ⟪v j,t⟫
  · obtain ⟨j,hj⟩ := he
    apply (hbound j t hj).trans
    apply mul_le_mul ((le_ciSup (f:=M) (by simp) j).trans (le_max_left _ _)) _
      (Real.exp_pos _).le ((hM j).trans ((le_ciSup (f:=M) (by simp) j).trans (le_max_left _ _)))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (ciInf_le (f:=d) (by simp) j)) (norm_nonneg _))
  · push Not at he
    have hcoord (i : I) : ‖⟪B i,t⟫‖ ≤ R := by
      rw [Real.norm_eq_abs,abs_le]
      have hp := he (i,true)
      have hn := he (i,false)
      simp [v] at hp hn
      exact ⟨by linarith,hp⟩
    have hn : ‖t‖ ≤ L := (B.norm_le_card_mul_iSup_norm_inner t).trans (by
      dsimp only [L]
      rw [Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (ciSup_le hcoord) (Real.sqrt_nonneg _))
    calc
      _ ≤ K := hk t
      _ ≤ K*Real.exp (δ*(L-‖t‖)) := le_mul_of_one_le_right hk0
        (Real.one_le_exp_iff.mpr (mul_nonneg hδ.le (sub_nonneg.mpr hn)))
      _ = (K*Real.exp (δ*L))*Real.exp (-δ*‖t‖) := by rw [mul_assoc,←Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

theorem exponential_representative (f : E → ℂ) (h₂ : MemLp f 2)
    (hb : Bornology.IsBounded {z : E × E | (wigner f z.1 z.2).re < 0}) :
    ∃ (g : E → ℂ) (M d : ℝ), Continuous g ∧ f =ᵐ[volume] g ∧
      0≤M ∧ 0<d ∧ ∀ t, ‖g t‖ ≤ M*Real.exp (-d*‖t‖) := by
  obtain ⟨g,hg,ht,hfg⟩ := continuous_representative_of_bounded_negativity f h₂ hb
  have hw := wigner_integrable_of_bounded_negativity f h₂ hb
  have hi : Integrable (fun z : E × E => wigner g z.1 z.2) (volume.prod volume) := by
    simpa only [← wigner_congr_ae hfg] using hw
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hb
  have pos (q : E) (hq : R < ‖q‖) : ∀ᵐ p ∂volume, 0 ≤ wigner g q p := by
    apply ae_of_all
    intro p
    rw [← wigner_congr_ae hfg]
    apply Complex.nonneg_iff.mpr
    refine ⟨?_,(wigner_im_zero f q p).symm⟩
    by_contra! hn
    exact hq.not_ge ((le_max_left _ _).trans (hR (q,p) hn))
  obtain ⟨M,d,hM,hd,hbd⟩ := exponential_bound hg (h₂.ae_eq hfg) ht hi R pos
  exact ⟨g,M,d,hg,hfg,hM,hd,hbd⟩

end WignerMultiDecay
