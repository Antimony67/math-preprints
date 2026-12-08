import Campaign.GagatsosOscillatoryPackets
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Asymptotic additivity of L¹ mass for finitely many moving packets
dominated in their own frames by fixed integrable envelopes. -/
noncomputable section
namespace GagatsosPacketAdditivity
open MeasureTheory Filter Set Finset Metric
open scoped Topology
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]

private theorem clip_sum (x g : ι→V) (unique : ∀ i j, g i ≠ 0 → g j ≠ 0 → i=j) :
    (∑ i, ‖x i‖) - ‖∑ i, x i‖ ≤ 2*∑ i, ‖x i-g i‖ := by
  classical
  have h : (∑ i, ‖g i‖) = ‖∑ i, g i‖ := by
    by_cases e : ∃ i, g i ≠ 0
    · obtain ⟨i,hi⟩ := e
      have hg (j : ι) (_ : j∈(Finset.univ : Finset ι)) (hj : j≠i) : g j=0 := by
        by_contra hn; exact hj (unique j i hn hi)
      rw [sum_eq_single_of_mem i (mem_univ _) hg]
      exact sum_eq_single_of_mem i (mem_univ _) (fun j hj hji => by rw [hg j hj hji,norm_zero])
    · push Not at e; simp [e]
  have a := sum_le_sum (s:=univ) (fun i _ => norm_le_norm_add_norm_sub (g i) (x i))
  have b := norm_le_norm_add_norm_sub (∑ i, x i) (∑ i, g i)
  simp_rw [norm_sub_rev (g _) (x _)] at a
  rw [norm_sub_rev,←sum_sub_distrib] at b
  have c := norm_sum_le univ (fun i => g i-x i)
  simp_rw [norm_sub_rev (g _) (x _)] at c
  rw [sum_add_distrib,h] at a
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem tail_vanish (F : E → ℝ) (hF : Integrable F) (δ : ℝ) (hδ : 0<δ) :
    Tendsto (fun R : ℝ => ∫ x : E, (ball (0:E) (R*δ))ᶜ.indicator F x) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=volume) (l:=atTop)
    (F:=fun (R:ℝ) (x:E) => (ball (0:E) (R*δ))ᶜ.indicator F x) (f:=fun _ => (0:ℝ))
    (fun x => ‖F x‖)
    (Eventually.of_forall (fun R => hF.1.indicator isOpen_ball.measurableSet.compl))
    (Eventually.of_forall (fun R => ae_of_all _ fun x => by
      by_cases e : x∈(ball (0:E) (R*δ))ᶜ <;> simp [e])) hF.norm
    (ae_of_all _ fun x => by
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_gt_atTop (‖x‖/δ)] with R hR
      have e : x∈ball (0:E) (R*δ) := by simpa [mem_ball,dist_zero_right] using (div_lt_iff₀ hδ).mp hR
      simp [e])
  simpa using h

/-- The centers need only have pairwise distances at least 2δ, for a fixed δ>0.
The packet profile itself may oscillate with the scale R. -/
theorem separated_mass (a : ι→E) (δ : ℝ) (hδ : 0<δ)
    (sep : ∀ i j, i≠j → 2*δ ≤ dist (a i) (a j))
    (H : ℝ→ι→E→V) (hH : ∀ R i, Integrable (H R i))
    (F : ι→E→ℝ) (hF : ∀ i, Integrable (F i))
    (dom : ∀ R i x, ‖H R i x‖ ≤ F i x) :
    Tendsto (fun R : ℝ => (∑ i, ∫x:E, ‖H R i x‖) -
      ∫x:E, ‖∑ i, H R i (x-R • a i)‖) atTop (𝓝 0) := by
  classical
  by_cases ht : Nonempty ι
  swap
  · have := not_nonempty_iff.mp ht; simp
  let B (R : ℝ) (i : ι) := ball (R • a i) (R*δ)
  let G (R : ℝ) (i : ι) (x : E) := H R i (x-R • a i)
  let T (R : ℝ) (i : ι) (x : E) := (B R i)ᶜ.indicator (fun y => F i (y-R • a i)) x
  have mB (R : ℝ) (i : ι) : MeasurableSet (B R i) := isOpen_ball.measurableSet
  have gi (R : ℝ) (i : ι) : Integrable (G R i) := by
    simpa only [G,sub_eq_add_neg,Function.comp_def] using
      ((measurePreserving_add_right volume (-(R • a i))).integrable_comp (hH R i).1).2 (hH R i)
  have ti (R : ℝ) (i : ι) : Integrable (T R i) := by
    apply Integrable.indicator _ (mB R i).compl
    simpa only [sub_eq_add_neg,Function.comp_def] using
      ((measurePreserving_add_right volume (-(R • a i))).integrable_comp (hF i).1).2 (hF i)
  have et (R : ℝ) (i : ι) : (∫x,T R i x)=∫x, (ball (0:E) (R*δ))ᶜ.indicator (F i) x := by
    rw [←integral_sub_right_eq_self ((ball (0:E) (R*δ))ᶜ.indicator (F i)) (R • a i)]
    apply integral_congr_ae; filter_upwards with x
    have bc : x∈B R i ↔ x-R • a i∈ball (0:E) (R*δ) := by simp [B,mem_ball,dist_eq_norm]
    by_cases e : x∈B R i
    · simp [T,e,bc.mp e]
    · have e' := mt bc.mpr e
      simp [T,e,e']
  have hpos (R : ℝ) (i : ι) : (∫x, ‖H R i x‖)=(∫x, ‖G R i x‖) :=
    (integral_sub_right_eq_self (fun x => ‖H R i x‖) (R • a i)).symm
  have sI (R : ℝ) : Integrable (fun x => ∑i, ‖G R i x‖) := integrable_finsetSum _ (fun i _ => (gi R i).norm)
  have nI (R : ℝ) : Integrable (fun x => ‖∑i, G R i x‖) := (integrable_finsetSum _ (fun i _ => gi R i)).norm
  have zeroLow (R : ℝ) : 0≤(∑i,∫x,‖G R i x‖)-(∫x,‖∑i, G R i x‖) := by
    rw [←integral_finsetSum univ (fun i _ => (gi R i).norm)]
    exact sub_nonneg.mpr (integral_mono (nI R) (sI R) (fun x => norm_sum_le _ _))
  have up (R : ℝ) (hr : 0≤R) : (∑i,∫x,‖G R i x‖)-(∫x,‖∑i,G R i x‖) ≤ 2*(∑i,∫x,T R i x) := by
    rw [←integral_finsetSum univ (fun i _ => (gi R i).norm),←integral_sub (sI R) (nI R),
      ←integral_finsetSum univ (fun i _ => ti R i),←integral_const_mul]
    apply integral_mono ((sI R).sub (nI R)) ((integrable_finsetSum univ (fun i _ => ti R i)).const_mul 2)
    intro x
    let g (i : ι) := (B R i).indicator (G R i) x
    have uniq (i j : ι) (hi : g i≠0) (hj : g j≠0) : i=j := by
      by_contra ne
      have d : Disjoint (B R i) (B R j) := by
        apply ball_disjoint_ball
        rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,←dist_eq_norm]
        linarith only [mul_le_mul_of_nonneg_left (sep i j ne) hr]
      have iB : x∈B R i := by by_contra hn; simp [g,hn] at hi
      have jB : x∈B R j := by by_contra hn; simp [g,hn] at hj
      exact Set.disjoint_left.mp d iB jB
    apply (clip_sum (fun i => G R i x) g uniq).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
    apply sum_le_sum
    intro i _
    by_cases hx : x∈B R i
    · simp [g,T,hx]
    · simpa [g,T,hx,G] using dom R i (x-R • a i)
  simp_rw [hpos]
  have vt : Tendsto (fun R : ℝ => 2*∑i,∫x,T R i x) atTop (𝓝 0) := by
    simp_rw [et]
    simpa using (tendsto_finsetSum univ (fun i _ => tail_vanish (F i) (hF i) δ hδ)).const_mul 2
  apply squeeze_zero' (Eventually.of_forall zeroLow) _ vt
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hr
  exact up R hr
end GagatsosPacketAdditivity
