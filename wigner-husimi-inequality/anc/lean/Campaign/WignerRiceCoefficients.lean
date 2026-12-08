import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coefficientwise positivity in the noncentral chi mean comparison for
the superpositions of the vacuum and the first photon. -/
noncomputable section
namespace WignerRiceCoefficients
open Finset Filter
open scoped Topology

def b : ℕ → ℚ
  | 0 => 1
  | k+1 => b k*((2*k+3)/(2*k+2))

def m (k : ℕ) : ℝ := Real.sqrt (Real.pi/2)*(b k:ℝ)

private theorem bpos (k : ℕ) : 0<b k := by
  induction k with
  | zero => norm_num [b]
  | succ k ih => exact mul_pos ih (by positivity)

theorem m_pos (k : ℕ) : 0<m k := mul_pos (Real.sqrt_pos.mpr (by positivity)) (by exact_mod_cast bpos k)

private theorem wallis_identity (k : ℕ) : (b k:ℝ)^2 * Real.Wallis.W k = 2*k+1 := by
  induction k with
  | zero => simp [b,Real.Wallis.W]
  | succ k ih =>
    rw [b,Real.Wallis.W_succ]
    push_cast
    have e : (b k:ℝ)^2 * Real.Wallis.W k = 2*k+1 := ih
    calc
      _ = ((b k:ℝ)^2 * Real.Wallis.W k)*((2*k+3)/(2*k+1)) := by field_simp
      _ = _ := by rw [e]; field_simp; ring

private def upperWallis (k : ℕ) : ℝ := (1+1/(4*k+2))*Real.Wallis.W k

private theorem upper_step (k : ℕ) : upperWallis k ≤ upperWallis (k+1) := by
  dsimp [upperWallis]
  rw [Real.Wallis.W_succ]
  push_cast
  field_simp
  nlinarith only [Real.Wallis.W_pos k]

private theorem wallis_lower (k : ℕ) : 2*(k:ℝ)+3/2 ≤ (m k)^2 := by
  have lim : Tendsto upperWallis atTop (𝓝 (Real.pi/2)) := by
    have t : Tendsto (fun k : ℕ => 4*(k:ℝ)+2) atTop atTop :=
      Tendsto.atTop_add (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<4)) tendsto_const_nhds
    have s := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop t
    have l := (s.const_add 1).mul Real.Wallis.tendsto_W_nhds_pi_div_two
    unfold upperWallis
    simpa only [add_zero,one_mul] using l
  have h := (monotone_nat_of_le_succ upper_step).ge_of_tendsto lim k
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg (b k:ℝ))
  rw [m,mul_pow,Real.sq_sqrt (by positivity)]
  refine le_trans ?_ h'
  have fact := wallis_identity k
  dsimp only [upperWallis]
  rw [mul_assoc,mul_comm (Real.Wallis.W k),fact]
  field_simp
  ring_nf
  exact le_rfl

/-- The average over the two counts in a fair binomial experiment. -/
private def avg (n : ℕ) : ((ℕ×ℕ) → ℝ) →ₗ[ℝ] ℝ where
  toFun F := (∑ k ∈ range (n+1), (n.choose k:ℝ)*F (k,n-k))/2^n
  map_add' F G := by simp only [Pi.add_apply,mul_add,sum_add_distrib,add_div]
  map_smul' a F := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [←mul_div_assoc, mul_sum]; congr 1
    apply sum_congr rfl; intro k _; ring

private theorem avg_at (n : ℕ) (F : ℕ×ℕ→ℝ) :
    avg n F = (∑ k ∈ range (n+1), (n.choose k:ℝ)*F (k,n-k))/2^n := rfl

private theorem avg_succ (n : ℕ) (F : ℕ×ℕ → ℝ) :
    avg (n+1) F = avg n (fun p => (F (p.1+1,p.2)+F (p.1,p.2+1))/2) := by
  rw [avg_at,avg_at,Finset.sum_choose_succ_mul (fun k l => F (k,l)) n,pow_succ]
  have e (k : ℕ) (hk : k∈range (n+1)) : n+1-k = n-k+1 := by have := mem_range.mp hk; omega
  rw [mul_comm (2^n),div_mul_eq_div_div]
  congr 1
  rw [←Finset.sum_add_distrib,Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  rw [e k hk]
  ring

private def D (j : ℕ) (p : ℕ×ℕ) : ℝ := ((p.1:ℝ)-p.2)^j

private theorem centered (n : ℕ) :
    avg n (D 0) = 1 ∧ avg n (D 2) = n ∧ avg n (D 4) = 3*(n:ℝ)^2-2*n ∧
      avg n (D 6) = 15*(n:ℝ)^3-30*(n:ℝ)^2+16*n := by
  induction n with
  | zero => norm_num [avg_at,D]
  | succ n ih =>
    obtain ⟨a,b₁,c,d⟩ := ih
    have s0 : avg (n+1) (D 0) = avg n (D 0) := by
      rw [avg_succ]; congr 1; ext p; simp [D]
    have s2 : avg (n+1) (D 2) = avg n (D 2 + D 0) := by
      rw [avg_succ]; congr 1; ext p; simp [D]; ring
    have s4 : avg (n+1) (D 4) = avg n (D 4 + (6:ℝ) • D 2 + D 0) := by
      rw [avg_succ]; congr 1; ext p; simp [D]; ring
    have s6 : avg (n+1) (D 6) = avg n (D 6 + (15:ℝ) • D 4 + (15:ℝ) • D 2 + D 0) := by
      rw [avg_succ]; congr 1; ext p; simp [D]; ring
    simp only [s0,s2,s4,s6,map_add,map_smul,smul_eq_mul,a,b₁,c,d,Nat.cast_succ]
    refine ⟨trivial,?_,?_,?_⟩ <;> first | trivial | ring



private theorem avg_le {n : ℕ} {F G : ℕ×ℕ→ℝ}
    (h : ∀ i j, i+j=n → F (i,j) ≤ G (i,j)) : avg n F ≤ avg n G := by
  apply div_le_div_of_nonneg_right _ (by positivity : 0≤(2:ℝ)^n)
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (h i (n-i) (by have := mem_range.mp hi; omega)) (by positivity)

private def A (n : ℕ) : ℝ := n+3/2

private def lo (n : ℕ) : ℕ×ℕ→ℝ :=
  A n • D 0 - (1/(2*A n)) • D 2 - (1/(8*A n^3)) • D 4 - (3/(8*A n^5)) • D 6

private theorem pointwise (i j n : ℕ) (h : i+j=n) : lo n (i,j) ≤ m i*m j := by
  have ha : 0<A n := by dsimp [A]; positivity
  let d : ℝ := (i:ℝ)-j
  let u := (d/A n)^2
  let H := (1-u)*(8+4*u+3*u^2)/8
  have hu : 0≤u := sq_nonneg _
  have hsum : (i:ℝ)+j=n := by exact_mod_cast h
  have hab : |d| ≤ A n := by
    rw [abs_le]; dsimp [d,A]; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
  have hu1 : u≤1 := by
    dsimp [u]; apply (sq_le_one_iff_abs_le_one _).mpr
    rw [abs_div,abs_of_pos ha,div_le_one ha]; exact hab
  have pos : 0≤u^3*(1-u)*(40+15*u+9*u^2) :=
    mul_nonneg (mul_nonneg (pow_nonneg hu _) (sub_nonneg.mpr hu1)) (by positivity)
  have hs : H^2 ≤ 1-u := by
    have e : 64*(1-u-H^2) = u^3*(1-u)*(40+15*u+9*u^2) := by dsimp [H]; ring
    linarith
  have square := mul_le_mul_of_nonneg_left hs (sq_nonneg (A n))
  have identity : (A n)^2*(1-u) = (2*(i:ℝ)+3/2)*(2*(j:ℝ)+3/2) := by
    dsimp [u]; field_simp [ha.ne']; dsimp [A,d]; rw [←hsum]; ring
  rw [identity] at square
  have prod := mul_le_mul (wallis_lower i) (wallis_lower j) (by positivity) (sq_nonneg (m i))
  have res : A n * H ≤ m i * m j := by
    apply le_of_sq_le_sq _ (mul_nonneg (m_pos _).le (m_pos _).le)
    rw [mul_pow,mul_pow]
    exact square.trans prod
  have e : lo n (i,j) = A n*H := by
    dsimp [lo,D,H,u,d]; field_simp [ha.ne']; ring
  rwa [e]

private def deficit (k : ℕ) : ℝ := 1/((2:ℝ)^k*(k+2).factorial)

private theorem deficit_le (n : ℕ) : avg n (fun p => deficit p.1) ≤ (3/4:ℝ)^n/2 := by
  have aux (k : ℕ) : deficit k ≤ (1/2:ℝ)^k/2 := by
    have hf : (2:ℝ) ≤ (k+2).factorial := by
      exact_mod_cast (Nat.factorial_le (by omega : 2≤k+2))
    dsimp [deficit]; rw [one_div_pow,div_div]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hf (by positivity))
  refine (avg_le (G:=fun p => (1/2:ℝ)^p.1/2) (fun i _ _ => aux i)).trans ?_
  rw [avg_at]
  have he : ∑ k ∈ range (n+1), (n.choose k:ℝ)*((1/2:ℝ)^k/2) = (1/2+1:ℝ)^n/2 := by
    rw [add_pow,Finset.sum_div]; apply sum_congr rfl; intro k _; rw [one_pow]; ring
  rw [he,show (3/4:ℝ)^n = (1/2+1:ℝ)^n/2^n by rw [←div_pow]; norm_num]
  apply le_of_eq; ring

private theorem polynomial_saving (n : ℕ) (hn : 20≤n) :
    n+1+1/(5*(n:ℝ)) < avg n (lo n) := by
  obtain ⟨a,b₁,c,d⟩ := centered n
  simp only [lo,map_sub,map_smul,a,b₁,c,d,smul_eq_mul,mul_one,A]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  push_cast
  rw [←sub_pos]
  field_simp
  ring_nf
  positivity

private theorem exponential_saving (n : ℕ) (hn : 20≤n) : (3/4:ℝ)^n/2 < 1/(5*(n:ℝ)) := by
  have aux (k : ℕ) (hk : 20≤k) : (3/4:ℝ)^k * (k:ℝ) < 2/5 := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h : (3/4:ℝ)*((k:ℝ)+1) ≤ k := by
        have : (20:ℝ)≤k := by exact_mod_cast hk
        linarith
      rw [pow_succ,Nat.cast_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_lt ih
  have pc : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  apply (lt_div_iff₀ (mul_pos (by norm_num) pc)).mpr
  linarith only [aux n hn]

private theorem large (n : ℕ) (hn : 20≤n) :
    n+1+avg n (fun p => deficit p.1) < avg n (fun p => m p.1*m p.2) := by
  have avg_lower : avg n (lo n) ≤ avg n (fun p => m p.1*m p.2) := avg_le (fun i j h => pointwise i j n h)
  exact ((add_lt_add_right ((deficit_le n).trans_lt (exponential_saving n hn)) _).trans
    (polynomial_saving n hn)).trans_le avg_lower


private def rational_check (n : ℕ) : Prop :=
  ((n:ℚ)+1)*2^n + ∑ k ∈ range (n+1), (n.choose k:ℚ)/(2^k*(k+2).factorial) <
  (157/100:ℚ) * ∑ k ∈ range (n+1), (n.choose k:ℚ)*(b k*b (n-k))

private instance (n : ℕ) : Decidable (rational_check n) := by unfold rational_check; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem small_checked : ∀ n : Fin 20, rational_check n := by decide +kernel

/-- An explicit strictly positive coefficient for every nonnegative degree.
The rational second summand on the left bounds the deficit of the
noncentral chi-square moment on the unit disk. -/
theorem coefficient_pos (n : ℕ) :
    ((n:ℝ)+1)*2^n + ∑ k ∈ range (n+1), (n.choose k:ℝ)/(2^k*(k+2).factorial) <
      ∑ k ∈ range (n+1), (n.choose k:ℝ)*(m k*m (n-k)) := by
  by_cases h : 20≤n
  · have bound := large n h
    simp only [avg_at, deficit, mul_one_div] at bound
    have pos : (0:ℝ)<2^n := by positivity
    apply (div_lt_div_iff_of_pos_right pos).mp
    simpa only [add_div,mul_div_cancel_right₀ _ pos.ne'] using bound
  · have q := small_checked ⟨n,by omega⟩
    change ((n:ℚ)+1)*2^n + ∑ k ∈ range (n+1), (n.choose k:ℚ)/(2^k*(k+2).factorial) <
      (157/100:ℚ) * ∑ k ∈ range (n+1), (n.choose k:ℚ)*(b k*b (n-k)) at q
    have qr : ((n:ℝ)+1)*2^n + ∑ k ∈ range (n+1), (n.choose k:ℝ)/(2^k*(k+2).factorial) <
      (157/100:ℝ) * ∑ k ∈ range (n+1), (n.choose k:ℝ)*((b k:ℝ)*(b (n-k):ℝ)) := by
        have cast := (Rat.cast_lt (K:=ℝ)).mpr q
        push_cast at cast
        exact cast
    apply qr.trans_le
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    have val : m k*m (n-k) = Real.pi/2*((b k:ℝ)*(b (n-k):ℝ)) := by
      dsimp [m]
      rw [show Real.sqrt (Real.pi/2)*(b k:ℝ)*(Real.sqrt (Real.pi/2)*(b (n-k):ℝ)) =
        Real.sqrt (Real.pi/2)^2 * ((b k:ℝ)*(b (n-k):ℝ)) by ring,Real.sq_sqrt (by positivity)]
    rw [val,←mul_assoc,mul_comm (157/100:ℝ) (n.choose k:ℝ),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have bnon (j : ℕ) : 0≤(b j:ℝ) := by exact_mod_cast (bpos j).le
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (bnon k) (bnon _))
    linarith [Real.pi_gt_d2]

#print axioms coefficient_pos
end WignerRiceCoefficients
