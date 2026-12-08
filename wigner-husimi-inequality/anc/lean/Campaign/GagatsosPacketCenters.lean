import Campaign.GagatsosPacketAssembly
import Mathlib.Tactic.IntervalCases

/-! Centers with distinct unordered midpoints and a strictly positive
separation. The positions are 3^j on the first coordinate of three modes. -/
noncomputable section
namespace GagatsosPacketCenters
open Finset GagatsosPacketAssembly
abbrev Three := EuclideanSpace ℝ (Fin 3)
def center {K : ℕ} (i : Fin K) : Three :=
  WithLp.toLp 2 (fun k : Fin 3 => if k=0 then (3^i.val : ℕ) else (0:ℝ))

private lemma sorted_exponents {i j k l : ℕ} (hi : i≤j) (hk : k≤l)
    (h : 3^i+3^j=3^k+3^l) : i=k ∧ j=l := by
  have m : j=l := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · apply (ne_of_lt (show 3^i+3^j < 3^k+3^l from ?_)) h
      calc
        3^i+3^j ≤ 3^j+3^j := Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hi) _
        _ < 3^(j+1) := by
          rw [pow_succ]
          have : 0<(3:ℕ)^j := by positivity
          omega
        _ ≤ 3^l := Nat.pow_le_pow_right (by decide) hlt
        _ ≤ _ := Nat.le_add_left _ _
    · apply (ne_of_lt (show 3^k+3^l < 3^i+3^j from ?_)) h.symm
      calc
        3^k+3^l ≤ 3^l+3^l := Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hk) _
        _ < 3^(l+1) := by
          rw [pow_succ]
          have : 0<(3:ℕ)^l := by positivity
          omega
        _ ≤ 3^j := Nat.pow_le_pow_right (by decide) hgt
        _ ≤ _ := Nat.le_add_left _ _
  subst l
  exact ⟨Nat.pow_right_injective (by decide : 2≤3) (Nat.add_right_cancel h),rfl⟩

theorem center_injective (K : ℕ) : Function.Injective (center (K:=K)) := by
  intro i j h
  have xy := congrArg (fun z : Three => z 0) h
  have eq : (3^i.val:ℕ)=(3^j.val:ℕ) := by exact_mod_cast (show ((3^i.val:ℕ):ℝ)=((3^j.val:ℕ):ℝ) by simpa [center] using xy)
  exact Fin.ext (Nat.pow_right_injective (by decide : 2≤3) eq)

theorem midpoint_injective (K : ℕ) :
    Function.Injective (fun u : Pair (Fin K) => mid (center u.1.1) (center u.1.2)) := by
  rintro ⟨⟨i,j⟩,hij⟩ ⟨⟨k,l⟩,hkl⟩ he
  have eq := congrArg (fun z : Phase Three => z.ofLp.1 0) he
  have sums : ((3^i.val:ℕ):ℝ)+((3^j.val:ℕ):ℝ)=((3^k.val:ℕ):ℝ)+((3^l.val:ℕ):ℝ) := by
    push_cast
    simp [mid,pos,WignerPostselection.pack,center] at eq
    linarith
  obtain ⟨p,q⟩ := sorted_exponents (i:=i.val) (j:=j.val) (k:=k.val) (l:=l.val) hij hkl (by exact_mod_cast sums)
  exact Subtype.ext (Prod.ext (Fin.ext p) (Fin.ext q))

/-- Finite injective families admit a common positive distance bound, even
when the index type has at most one point. -/
theorem spacing {ι X : Type*} [Fintype ι] [MetricSpace X] (f : ι→X) (hf : Function.Injective f) :
    ∃ r : ℝ, 0<r ∧ ∀ i j, i≠j → 2*r ≤ dist (f i) (f j) := by
  classical
  let s : Finset ℝ := insert 1 ((univ.filter (fun p : ι×ι => p.1≠p.2)).image (fun p => dist (f p.1) (f p.2)))
  have ne : s.Nonempty := ⟨1,mem_insert_self ..⟩
  have hp : 0<s.min' ne := by
    have h := s.min'_mem ne
    rcases mem_insert.mp h with he|hm
    · rw [he]; norm_num
    · obtain ⟨p,hp,eq⟩ := mem_image.mp hm
      rw [←eq]
      exact dist_pos.mpr (hf.ne (mem_filter.mp hp).2)
  refine ⟨s.min' ne/2,by positivity,?_⟩
  intro i j hij
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  apply s.min'_le
  apply mem_insert_of_mem
  exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,rfl⟩

theorem packet_spacing (K : ℕ) :
    (∃ δ : ℝ, 0<δ ∧ ∀ u v : Pair (Fin K),u≠v →
      2*δ ≤ dist (mid (center u.1.1) (center u.1.2)) (mid (center v.1.1) (center v.1.2))) ∧
    (∃ ε : ℝ, 0<ε ∧ ∀ i j : Fin K,i≠j → 2*ε ≤ dist (pos (center i)) (pos (center j))) := by
  refine ⟨spacing _ (midpoint_injective K),spacing _ ?_⟩
  intro i j h
  exact center_injective K (congrArg (fun z : Phase Three => z.ofLp.1) h)

end GagatsosPacketCenters
