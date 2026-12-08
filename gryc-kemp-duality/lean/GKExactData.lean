import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

/-! The rational coefficient and moment certificate for the degree-20
polynomial witness to the Gryc--Kemp dual pairing conjecture. -/
namespace GKExactData

def scale : ℚ := 13/14
def weights : List ℚ := [3,8,-2,7,7,-5]

/-- Coefficient of z^k. Only degrees 0, 4, 8, 12, 16, 20 occur. -/
def c (k : ℕ) : ℚ :=
  if k%4=0 then weights[k/4]?.getD 0 / (4^(k/4)*(2*(k/4)).factorial : ℚ) else 0

def conv (k : ℕ) : ℚ :=
  ((List.range (k+1)).map fun j : ℕ => c j * c (k-j)).sum

def A : ℚ :=
  ((List.range 21).map fun j : ℕ => scale^j * c j^2 * j.factorial).sum

def B : ℚ :=
  ((List.range 41).map fun j : ℕ => conv j^2 * j.factorial / 2^j).sum

set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem A_exact : A=788073485367739729924969644341/21933131150205859020295634944 := by decide +kernel
theorem B_exact : B=7773419935444835319481413/18889465931478580854784 := by decide +kernel
theorem margin : (13/10:ℚ)*4*B < 27*scale^2*(1-scale)*A^2 := by decide +kernel
theorem A_pos : 0<A := by rw [A_exact]; norm_num
theorem B_pos : 0<B := by rw [B_exact]; norm_num

#print axioms margin
end GKExactData
