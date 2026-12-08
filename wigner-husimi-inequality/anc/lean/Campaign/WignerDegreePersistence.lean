import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Polynomial.Basic
import Campaign.WignerHermiteRadii
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! A family of polynomials whose roots all start in the unit disk cannot
lose its degree while avoiding zeros on the unit circle. The analytic step
is the minimum modulus principle on a disk, applied to the reversed family. -/

noncomputable section
namespace WignerDegreePersistence

open Set Metric Finset Polynomial

private abbrev Disk := closedBall (0 : ℂ) 1
private abbrev Boundary := sphere (0 : ℂ) 1

private theorem closed_projection {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (r : X → Y → Prop)
    (hr : IsClosed {p : X × Y | r p.1 p.2}) : IsClosed {x | ∃ y, r x y} := by
  convert isClosedMap_fst_of_compactSpace _ hr using 1
  ext x
  simp [Set.mem_image]

private theorem boundary_minimum {f : ℂ → ℂ} (hc : Continuous f)
    (hd : DifferentiableOn ℂ f (ball 0 1)) (h : ∀ z ∈ Disk, f z ≠ 0) :
    ∃ u ∈ Boundary, ∀ z ∈ Disk, ‖f u‖ ≤ ‖f z‖ := by
  have inv : DiffContOnCl ℂ (fun z => (f z)⁻¹) (ball 0 1) := DiffContOnCl.mk_ball
    (hd.inv (fun z hz => h z (ball_subset_closedBall hz)))
    (hc.continuousOn.inv₀ h)
  obtain ⟨u, hub, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    (nonempty_ball.mpr (by norm_num)) inv
  have hu : u ∈ Boundary := frontier_ball_subset_sphere hub
  refine ⟨u, hu, ?_⟩
  intro z hz
  have hm := isMaxOn_iff.mp hmax z ((closure_ball (0:ℂ) one_ne_zero).symm ▸ hz)
  apply (inv_le_inv₀ (norm_pos_iff.mpr (h z hz))
    (norm_pos_iff.mpr (h u (sphere_subset_closedBall hu)))).mp
  simpa using hm

/-- If a continuous family of holomorphic sections never vanishes on the
circle and one section is zero-free on the closed disk, every section is. -/
theorem holomorphic_disk_persistence {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (F : X → ℂ → ℂ) (hc : Continuous (fun p : X × ℂ => F p.1 p.2))
    (hd : ∀ x, DifferentiableOn ℂ (F x) (ball 0 1))
    (hb : ∀ x z, ‖z‖=1 → F x z ≠ 0)
    (x₀ : X) (h₀ : ∀ z, ‖z‖ ≤ 1 → F x₀ z ≠ 0) :
    ∀ x z, ‖z‖ ≤ 1 → F x z ≠ 0 := by
  let G : Set X := {x | ∀ z ∈ Disk, F x z ≠ 0}
  have hopen : IsOpen G := by
    have hbad : IsClosed {x | ∃ z : Disk, F x z = 0} :=
      closed_projection (fun x (z : Disk) => F x z = 0)
        (isClosed_eq (hc.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))) continuous_const)
    have hset : G = {x | ∃ z : Disk, F x z = 0}ᶜ := by ext; simp [G]
    rw [hset]
    exact hbad.isOpen_compl
  have hclosed : IsClosed G := by
    let R (x : X) (u : Boundary) := ∀ z : Disk, ‖F x u‖ ≤ ‖F x z‖
    have hproject : IsClosed {x | ∃ u, R x u} := by
      apply closed_projection
      change IsClosed {p : X × Boundary | ∀ z : Disk, ‖F p.1 p.2‖ ≤ ‖F p.1 z‖}
      simp only [Set.ofPred_forall]
      apply isClosed_iInter
      intro z
      exact isClosed_le (hc.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).norm
        (hc.comp (continuous_fst.prodMk continuous_const)).norm
    have hset : G = {x | ∃ u, R x u} := by
      ext x
      constructor
      · intro hx
        obtain ⟨u,hu,hmin⟩ := boundary_minimum
          (hc.comp (continuous_const.prodMk continuous_id)) (hd x) hx
        exact ⟨⟨u,hu⟩, fun z => hmin z z.property⟩
      · rintro ⟨u, hu⟩ z hz hf
        have hmin := hu ⟨z,hz⟩
        change ‖F x u‖ ≤ ‖F x z‖ at hmin
        rw [hf, norm_zero] at hmin
        exact (not_le_of_gt (norm_pos_iff.mpr (hb x u
          (mem_sphere_zero_iff_norm.mp u.property)))) hmin
    rwa [hset]
  have hcl : IsClopen G := ⟨hclosed, hopen⟩
  have hall := hcl.eq_univ ⟨x₀, fun z hz => h₀ z (mem_closedBall_zero_iff.mp hz)⟩
  intro x z hz
  have hx : x ∈ G := hall ▸ Set.mem_univ x
  exact hx z (mem_closedBall_zero_iff.mpr hz)

/-- The ordinary and degree-N reversed sums keep N fixed when a top
coefficient vanishes. -/
def forward (n : ℕ) (a : ℕ → ℂ) (z : ℂ) := ∑ k ∈ range (n+1), a k * z^k
def reverse (n : ℕ) (a : ℕ → ℂ) (z : ℂ) := ∑ k ∈ range (n+1), a k * z^(n-k)

theorem reverse_zero (n : ℕ) (a : ℕ → ℂ) : reverse n a 0 = a n := by
  rw [reverse, sum_range_succ]
  have h : ∑ k ∈ range n, a k * (0:ℂ)^(n-k) = 0 := by
    apply sum_eq_zero
    intro k hk
    have hkn : k < n := mem_range.mp hk
    simp [zero_pow (by omega : n-k ≠ 0)]
  simp [h]

theorem reverse_eq {z : ℂ} (hz : z ≠ 0) (n : ℕ) (a : ℕ → ℂ) :
    reverse n a z = z^n * forward n a z⁻¹ := by
  rw [reverse, forward, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k≤n := by have := mem_range.mp hk; omega
  have hp : z^n = z^(n-k)*z^k := by rw [←pow_add, Nat.sub_add_cancel hkn]
  rw [hp, inv_pow]
  field_simp

/-- Continuity of the coefficients through order N suffices. The conclusion
includes persistence of all roots in the open disk as well as the top
coefficient. -/
theorem coefficient_persistence {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (n : ℕ) (a : X → ℕ → ℂ) (hc : ∀ k ≤ n, Continuous (fun x => a x k))
    (hb : ∀ x z, ‖z‖=1 → forward n (a x) z ≠ 0)
    (x₀ : X) (hdegree : a x₀ n ≠ 0)
    (hroots : ∀ z, forward n (a x₀) z = 0 → ‖z‖ < 1) :
    ∀ x, a x n ≠ 0 ∧ ∀ z, forward n (a x) z = 0 → ‖z‖ < 1 := by
  let F := fun x => reverse n (a x)
  have hcF : Continuous (fun p : X × ℂ => F p.1 p.2) := by
    unfold F reverse
    apply continuous_finsetSum
    intro k hk
    exact ((hc k (by have := mem_range.mp hk; omega)).comp continuous_fst).mul
      (continuous_snd.pow _)
  have hdF (x : X) : DifferentiableOn ℂ (F x) (ball 0 1) := by
    unfold F reverse
    fun_prop
  have bound (x : X) (z : ℂ) (hz : ‖z‖=1) : F x z ≠ 0 := by
    have hn : z≠0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
    rw [show F x z = _ from reverse_eq hn n (a x)]
    exact mul_ne_zero (pow_ne_zero _ hn) (hb x _ (by simp [hz]))
  have start (z : ℂ) (hz : ‖z‖ ≤ 1) : F x₀ z ≠0 := by
    by_cases he : z=0
    · subst z
      simpa only [F,reverse_zero] using hdegree
    rw [show F x₀ z = _ from reverse_eq he n (a x₀)]
    apply mul_ne_zero (pow_ne_zero _ he)
    intro hr
    have small := hroots _ hr
    rw [norm_inv, inv_lt_one₀ (norm_pos_iff.mpr he)] at small
    exact (not_lt_of_ge hz) small
  have whole := holomorphic_disk_persistence F hcF hdF bound x₀ start
  intro x
  refine ⟨by simpa [F,reverse_zero] using whole x 0 (by simp), ?_⟩
  intro z hr
  by_contra! hge
  have hn : z≠0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le zero_lt_one hge))
  have hzinv : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv, inv_le_one₀ (norm_pos_iff.mpr hn)]; exact hge
  have hz := whole x z⁻¹ hzinv
  rw [show F x z⁻¹ = _ from reverse_eq (inv_ne_zero hn) n (a x), inv_inv, hr, mul_zero] at hz
  exact hz rfl

/-- Elementary initialization for a strictly dominant leading term. -/
theorem dominant_initial (n : ℕ) (a : ℕ → ℂ) (h : ∑ k ∈ range n, ‖a k‖ < ‖a n‖) :
    a n ≠ 0 ∧ ∀ z, forward n a z = 0 → ‖z‖ < 1 := by
  have hn : 0 < ‖a n‖ := (sum_nonneg (fun k _ => norm_nonneg (a k))).trans_lt h
  refine ⟨norm_pos_iff.mp hn, ?_⟩
  intro z hz
  by_contra! hge
  rw [forward, sum_range_succ] at hz
  have hsum : ∑ k ∈ range n, a k * z^k = -(a n * z^n) := eq_neg_of_add_eq_zero_left hz
  have hu : ‖∑ k ∈ range n, a k * z^k‖ < ‖a n * z^n‖ := by
    calc
      _ ≤ ∑ k ∈ range n, ‖a k * z^k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ range n, ‖a k‖ * ‖z‖^n := by
        apply sum_le_sum
        intro k hk
        rw [norm_mul,norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hge (mem_range.mp hk).le) (norm_nonneg _)
      _ = (∑ k ∈ range n, ‖a k‖) * ‖z‖^n := (sum_mul ..).symm
      _ < ‖a n * z^n‖ := by
        rw [norm_mul,norm_pow]
        exact mul_lt_mul_of_pos_right h (pow_pos (zero_lt_one.trans_le hge) _)
  simp [hsum] at hu

/-- Ordinary complex-polynomial form of degree persistence. The initial
degree is exact and every initial root lies strictly inside the disk. -/
theorem polynomial_degree_persistence {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (P : X → ℂ[X]) (n : ℕ) (hcap : ∀ x, (P x).natDegree ≤ n)
    (hc : ∀ k ≤ n, Continuous (fun x => (P x).coeff k))
    (hb : ∀ x z, ‖z‖ = 1 → (P x).eval z ≠ 0)
    (x₀ : X) (hd : (P x₀).natDegree = n)
    (hr : ∀ z, (P x₀).IsRoot z → ‖z‖ < 1) :
    ∀ x, (P x).natDegree = n ∧ ∀ z, (P x).IsRoot z → ‖z‖ < 1 := by
  have heval (x : X) (z : ℂ) : forward n (P x).coeff z = (P x).eval z := by
    have ex := (P x).as_sum_range_C_mul_X_pow' (n := n+1) (by have := hcap x; omega)
    conv_rhs => rw [ex]
    simp [forward, Polynomial.eval_finsetSum]
  have p₀ : P x₀ ≠ 0 := by
    intro hp
    have h := hb x₀ 1 (by simp)
    simp [hp] at h
  have top₀ : (P x₀).coeff n ≠ 0 := by
    rw [← hd, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr p₀
  have h := coefficient_persistence n (fun x => (P x).coeff) hc
    (fun x z hz => heval x z ▸ hb x z hz) x₀ top₀
    (fun z hz => hr z ((heval x₀ z).symm.trans hz))
  intro x
  exact ⟨natDegree_eq_of_le_of_coeff_ne_zero (hcap x) (h x).1,
    fun z hz => (h x).2 z ((heval x z).trans hz)⟩

/-- A version on the real interval used for rotating Hermite states:
one point with a strictly dominant highest harmonic suffices. -/
theorem top_coefficient_ne_on_ray (n : ℕ) (a : ℝ → ℕ → ℂ) (r : ℝ)
    (hc : ∀ k ≤ n, ContinuousOn (fun x => a x k) (Ioi r))
    (hb : ∀ x, r < x → ∀ z, ‖z‖ = 1 → forward n (a x) z ≠ 0)
    (hstart : ∃ x, r < x ∧ ∑ k ∈ range n, ‖a x k‖ < ‖a x n‖) :
    ∀ x, r < x → a x n ≠ 0 := by
  obtain ⟨x₀, hx₀, h₀⟩ := hstart
  have h := dominant_initial n (a x₀) h₀
  let := Subtype.preconnectedSpace (isPreconnected_Ioi (a := r))
  have hall := coefficient_persistence (X := Ioi r) n (fun x => a x)
    (fun k hk => (hc k hk).domRestrict)
    (fun x => hb x x.property) ⟨x₀,hx₀⟩ h.1 h.2
  exact fun x hx => (hall ⟨x,hx⟩).1

open Filter Topology

/-- Distinct polynomial degrees give a strictly dominant highest harmonic
at every sufficiently large positive parameter, with arbitrary fixed complex
weights and nonzero highest weight. -/
theorem polynomial_weights_eventually_dominant (n : ℕ) (p : ℕ → ℝ[X]) (b : ℕ → ℂ)
    (hp : ∀ k < n, (p k).degree < (p n).degree) (ht : p n ≠ 0) (hb : b n ≠ 0) :
    ∀ᶠ x : ℝ in atTop,
      ∑ k ∈ range n, ‖b k * Complex.ofReal ((p k).eval x)‖ < ‖b n * Complex.ofReal ((p n).eval x)‖ := by
  have hlim (k : ℕ) (hk : k ∈ range n) :
      Tendsto (fun x : ℝ => ‖b k‖ * ‖(p k).eval x / (p n).eval x‖) atTop (𝓝 0) := by
    simpa using ((p k).div_tendsto_atTop_zero_of_degree_lt (p n) (hp k (mem_range.mp hk))).norm.const_mul ‖b k‖
  have hsum : Tendsto (fun x : ℝ =>
      ∑ k ∈ range n, ‖b k‖ * ‖(p k).eval x / (p n).eval x‖) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range n) hlim
  filter_upwards [hsum.eventually_lt_const (norm_pos_iff.mpr hb),
    (p n).eventually_atTop_not_isRoot ht] with x h hn
  have hpn : 0 < ‖(p n).eval x‖ := norm_pos_iff.mpr hn
  have hm := mul_lt_mul_of_pos_right h hpn
  simp only [sum_mul, norm_div, mul_assoc, div_mul_cancel₀ _ hpn.ne'] at hm
  simpa only [norm_mul, Complex.norm_real] using hm

/-- In the probabilists' coordinate x, nonvanishing of all rotations above
r forces every real degree-N Hermite zero to lie at or below r. The complex
weights include any Hermite normalization constants. -/
theorem hermite_root_le_of_rotations (n : ℕ) (b : ℕ → ℂ) (hb : b n ≠ 0) (r : ℝ)
    (hrot : ∀ x, r < x → ∀ u, ‖u‖ = 1 →
      forward n (fun k => b k * Complex.ofReal (WignerHermiteRadii.he k x)) u ≠ 0) :
    ∀ x : ℝ, WignerHermiteRadii.he n x = 0 → x ≤ r := by
  let p := fun k => (hermite k).map (Int.castRingHom ℝ)
  have he (k : ℕ) (x : ℝ) : WignerHermiteRadii.he k x = (p k).eval x := by
    rw [WignerHermiteRadii.he_eq_eval, ← Polynomial.eval_map]
  have hd (k : ℕ) : (p k).degree = k := by
    rw [show p k = _ from rfl, degree_map_eq_of_leadingCoeff_ne_zero _ (by simp), degree_hermite]
  have hdom := polynomial_weights_eventually_dominant n p b
    (fun k hk => by rw [hd k, hd n]; exact_mod_cast hk)
    (((hermite_monic n).map (Int.castRingHom ℝ)).ne_zero) hb
  obtain ⟨y,hy,hy'⟩ := ((eventually_gt_atTop r).and hdom).exists
  have htop := top_coefficient_ne_on_ray n
    (fun (x : ℝ) k => b k * Complex.ofReal ((p k).eval x)) r
    (fun k _ => (continuous_const.mul (Complex.continuous_ofReal.comp (p k).continuous)).continuousOn)
    (fun x hx u hu => by simpa only [he] using hrot x hx u hu)
    ⟨y,hy,hy'⟩
  intro x hx
  by_contra! hxr
  rw [he] at hx
  simpa [hx] using htop x hxr

#print axioms holomorphic_disk_persistence
#print axioms polynomial_degree_persistence
#print axioms top_coefficient_ne_on_ray
#print axioms hermite_root_le_of_rotations
end WignerDegreePersistence
