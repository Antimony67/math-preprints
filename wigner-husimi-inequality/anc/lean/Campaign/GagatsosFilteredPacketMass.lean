import Campaign.GagatsosFinitePacketAngles
import Campaign.GagatsosComplexPackets
import Mathlib.Algebra.BigOperators.Fin

/-! Ordered pairs of physical packet overlaps for an equally spaced finite
family of complex Gaussian precisions. The off-diagonal ordered sum is exactly
the finite-filter root-of-unity sum, with its multiplicity and normalization. -/
noncomputable section
namespace GagatsosFilteredPacketMass
open Finset Complex GagatsosComplexPackets GagatsosFinitePacketAngles
open scoped ComplexConjugate

def diskPoint {K : ℕ} (t : ℝ) (i : Fin K) : ℂ := (t:ℂ)*(root K)^(i:ℕ)

def precision {K : ℕ} (t : ℝ) (i : Fin K) : ℂ :=
  (1-diskPoint t i)/(1+diskPoint t i)

private theorem norm_root_pow {K : ℕ} (hk : 0<K) (j : ℕ) : ‖(root K)^j‖=1 := by
  rw [norm_pow,(primitive hk.ne').norm'_eq_one hk.ne',one_pow]

theorem norm_diskPoint {K : ℕ} (t : ℝ) (ht : 0≤t) (i : Fin K) : ‖diskPoint t i‖=t := by
  rw [diskPoint,norm_mul,norm_root_pow (Nat.zero_lt_of_lt i.isLt),mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]

private theorem plus_ne_zero {z : ℂ} (h : ‖z‖<1) : 1+z≠0 := by
  intro he
  have eq : z= -1 := by linear_combination he
  simp [eq] at h

theorem precision_pos {K : ℕ} (t : ℝ) (ht : 0≤t) (h1 : t<1) (i : Fin K) : 0 < (precision t i).re := by
  let z := diskPoint t i
  have hz : ‖z‖=t := norm_diskPoint t ht i
  have hd := plus_ne_zero (hz.trans_lt h1)
  have unit : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq,hz]
    nlinarith only [mul_pos (sub_pos.mpr h1) (by linarith : 0<1+t)]
  change 0 < ((1-z)/(1+z)).re
  rw [Complex.div_re,←add_div]
  apply div_pos _ (Complex.normSq_pos.mpr hd)
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
  rw [Complex.normSq_apply] at unit
  linarith only [unit]

theorem zeta_precision {K : ℕ} (t : ℝ) (ht : 0≤t) (h1 : t<1) (i : Fin K) :
    zeta (precision t i) = diskPoint t i := by
  let z := diskPoint t i
  have hd : 1+z≠0 := plus_ne_zero ((norm_diskPoint t ht i).trans_lt h1)
  have hs : 1+precision t i≠0 := by
    intro he
    have h := congrArg Complex.re he
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at h
    linarith [precision_pos t ht h1 i]
  rw [zeta,div_eq_iff hs,precision]
  change 1-(1-z)/(1+z)=z*(1+(1-z)/(1+z))
  field_simp
  ring

private theorem diskPoint_pair {K : ℕ} [NeZero K] (t : ℝ) (i d : Fin K) :
    conj (diskPoint t i)*diskPoint t (i+d) = (t:ℂ)^2*(root K)^(d:ℕ) := by
  have hk : 0<K := Nat.pos_of_ne_zero (NeZero.ne _)
  have modpow (m : ℕ) : (root K)^(m%K)=(root K)^m := by
    have md := pow_mod_orderOf (root K) m
    rwa [←(primitive hk.ne').eq_orderOf] at md
  have unit : conj ((root K)^(i:ℕ))*(root K)^(i:ℕ)=1 := by
    rw [Complex.conj_mul',norm_root_pow hk]; norm_num
  rw [diskPoint,diskPoint,Fin.val_add,modpow,pow_add,map_mul,Complex.conj_ofReal]
  linear_combination (t:ℂ)^2*(root K)^(d:ℕ)*unit

private def ratio {K : ℕ} (t : ℝ) (i j : Fin K) : ℝ :=
  ‖overlap (precision t i) 1‖*‖overlap (precision t j) 1‖ /
    ‖overlap (precision t i) (precision t j)‖

private theorem shift_value {K : ℕ} [NeZero K] (t : ℝ) (ht : 0≤t) (h1 : t<1) (i d : Fin K) :
    (ratio t i (i+d))^3 = ‖1-(t:ℂ)^2*(root K)^(d:ℕ)‖^(3/2:ℝ) := by
  have e := siegel_overlap_ratio (precision t i) (precision t (i+d)) (precision_pos t ht h1 _) (precision_pos t ht h1 _)
  rw [zeta_precision t ht h1,zeta_precision t ht h1,diskPoint_pair] at e
  change (ratio t i (i+d))^2 = _ at e
  rw [←e,←Real.rpow_two (ratio t i (i+d)),←Real.rpow_mul (show 0≤ratio t i (i+d) by unfold ratio; positivity)]
  norm_num

private theorem sum_skip_zero (k : ℕ) (F : ℕ→ℝ) :
    (∑ d : Fin (k+1), if d=0 then 0 else F (d:ℕ)) = ∑ n ∈ range k,F (n+1) := by
  rw [Fin.sum_univ_succ]
  simp only [ite_true,Fin.succ_ne_zero,ite_false,zero_add,Fin.val_succ]
  exact Fin.sum_univ_eq_sum_range (fun n => F (n+1)) k

/-- Reindex each row by its cyclic difference and count the ordered pairs.
The overlap on the left is the complex Gaussian Lebesgue integral. -/
theorem cyclic_overlap_sum (K : ℕ) (hk : 0<K) (t : ℝ) (ht : 0≤t) (h1 : t<1) :
    (2/Real.pi)/(K:ℝ)^2 *
      (∑ i : Fin K, ∑ j : Fin K, if i=j then 0 else
        (‖overlap (precision t i) 1‖*‖overlap (precision t j) 1‖/
         ‖overlap (precision t i) (precision t j)‖)^3) = crossRatio K t := by
  cases K with
  | zero => omega
  | succ k =>
    let F := fun n : ℕ => ‖1-(t:ℂ)^2*(root (k+1))^n‖^(3/2:ℝ)
    let entry := fun i j : Fin (k+1) => if i=j then 0 else (ratio t i j)^3
    have row (i : Fin (k+1)) : (∑ j, entry i j)=∑ n ∈ range k,F (n+1) := by
      rw [←sum_skip_zero k F]
      symm
      apply Fintype.sum_equiv (Equiv.addLeft i)
      intro d
      change (if d=0 then 0 else F (d:ℕ)) = (if i=i+d then 0 else (ratio t i (i+d))^3)
      by_cases h : d=0
      · subst d; simp
      · have hdiff : i≠i+d := by
          intro eq
          exact h (add_left_cancel (show i+d=i+0 by simpa using eq.symm))
        rw [ite_eq_right h,ite_eq_right hdiff]
        exact (shift_value t ht h1 i d).symm
    change (2/Real.pi)/((k+1:ℕ):ℝ)^2*(∑ i : Fin (k+1),∑ j,entry i j)=_
    simp_rw [row]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,crossRatio,Nat.add_sub_cancel]
    dsimp only [F]
    push_cast
    field_simp

private theorem filtered_gap {K : ℕ} (hk : 0<K) (h : 1<crossRatio K finiteFilter) :
    (K:ℝ)^2 < (2/Real.pi) *
      (∑ i : Fin K, ∑ j : Fin K, if i=j then 0 else
        (‖overlap (precision finiteFilter i) 1‖*‖overlap (precision finiteFilter j) 1‖/
         ‖overlap (precision finiteFilter i) (precision finiteFilter j)‖)^3) := by
  rw [←cyclic_overlap_sum K hk finiteFilter (by norm_num [finiteFilter]) (by norm_num [finiteFilter])] at h
  have hp : (0:ℝ)<K := by exact_mod_cast hk
  field_simp at h ⊢
  linarith only [h]

theorem twelve_actual_gap :
    (12:ℝ)^2 < (2/Real.pi) *
      (∑ i : Fin 12, ∑ j : Fin 12, if i=j then 0 else
        (‖overlap (precision finiteFilter i) 1‖*‖overlap (precision finiteFilter j) 1‖/
         ‖overlap (precision finiteFilter i) (precision finiteFilter j)‖)^3) := filtered_gap (by decide) twelve_finite

theorem ten_actual_gap :
    (10:ℝ)^2 < (2/Real.pi) *
      (∑ i : Fin 10, ∑ j : Fin 10, if i=j then 0 else
        (‖overlap (precision finiteFilter i) 1‖*‖overlap (precision finiteFilter j) 1‖/
         ‖overlap (precision finiteFilter i) (precision finiteFilter j)‖)^3) := filtered_gap (by decide) ten_finite

#print axioms cyclic_overlap_sum
#print axioms twelve_actual_gap
#print axioms ten_actual_gap
end GagatsosFilteredPacketMass
