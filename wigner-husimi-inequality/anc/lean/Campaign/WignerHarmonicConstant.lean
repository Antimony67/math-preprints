import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace WignerHarmonicConstant
open Real Finset Filter
open scoped Topology

def term (n : ℕ) : ℝ := 1 / (((n:ℝ)+1)*(4*((n:ℝ)+1)^2-1))

private theorem partial_sum (n : ℕ) : ∑ j ∈ range n, term j =
    2*((harmonic (2*n):ℝ)-(harmonic n:ℝ)) + 1/(2*(n:ℝ)+1)-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,show 2*(n+1)=2*n+1+1 by omega,
      harmonic_succ (2*n+1),harmonic_succ (2*n),harmonic_succ n]
    dsimp [term]
    push_cast
    have p : 0 < 4*((n:ℝ)+1)^2-1 := by nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
    rw [show 4*((n:ℝ)+1)^2-1=(2*(n:ℝ)+1)*(2*(n:ℝ)+3) by ring]
    field_simp
    ring

theorem coefficient_sum :
    HasSum (fun n : ℕ => 1/(((n:ℝ)+1)*(4*((n:ℝ)+1)^2-1))) (2*log 2-1) := by
  change HasSum term _
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => by
    have : 0 < 4*((n:ℝ)+1)^2-1 := by nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
    dsimp [term]; positivity) _).2
  simp only [partial_sum]
  have h : Tendsto (fun n : ℕ => (harmonic (2*n):ℝ)-(harmonic n:ℝ)) atTop (𝓝 (log 2)) := by
    have hn : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (f:=fun n : ℕ => n) (fun n => by omega) tendsto_id
    have hh := ((tendsto_harmonic_sub_log.comp hn).sub tendsto_harmonic_sub_log).add_const (log 2)
    rw [sub_self,zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hpos
    simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num) (by exact_mod_cast hpos.ne')]
    ring
  have hd : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hv := (h.const_mul 2).add (tendsto_inv_atTop_zero.comp hd)
  simpa only [one_div,Function.comp_def,add_zero] using hv.sub_const 1

#print axioms coefficient_sum
end WignerHarmonicConstant
