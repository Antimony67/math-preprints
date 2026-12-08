import Mathlib.Data.Nat.Choose.Sum
import Campaign.WignerDegreePersistence

/-! Addition formula for the probabilists' Hermite polynomials over the complex field. -/
noncomputable section
open Polynomial Finset
namespace WignerHermiteShift

def H (n : ℕ) : ℂ[X] := (hermite n).map (Int.castRingHom ℂ)

private theorem raise (n : ℕ) : H (n+1) = X*H n - (H n).derivative := by
  simp [H, hermite_succ, derivative_map]

def term (z : ℂ) (n i : ℕ) : ℂ[X] := C ((n.choose i:ℂ) * z^(n-i))*H i

theorem hermite_shift (n : ℕ) (z : ℂ) :
    (H n).comp (C z+X) = ∑ i ∈ range (n+1), term z n i := by
  induction n with
  | zero => simp [H, term,hermite_zero]
  | succ n ih =>
    have d := congrArg derivative ih
    simp only [derivative_comp,derivative_add,derivative_C,derivative_X,zero_add,one_mul] at d
    rw [raise, sub_comp, mul_comp, X_comp, ih, d]
    have split := Finset.sum_choose_succ_mul (R:=ℂ[X]) (fun i j => C (z^j)*H i) n
    have term' (n i : ℕ) : term z n i = (n.choose i:ℂ[X]) * (C z)^(n-i)*H i := by
      simp [term,C_mul]
    simp_rw [term']
    simp only [map_pow, ←mul_assoc] at split
    rw [split]
    rw [mul_sum, derivative_sum, ←sum_sub_distrib, ←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' : i≤n := by have := mem_range.mp hi; omega
    rw [show n+1-i=n-i+1 by omega, pow_succ, raise]
    have constant : (n.choose i:ℂ[X]) * C z ^ (n-i) = C ((n.choose i:ℂ) * z^(n-i)) := by simp
    rw [constant,derivative_mul,derivative_C, zero_mul,zero_add]
    simp only [map_mul,map_natCast,map_pow]
    ring
#print axioms hermite_shift
end WignerHermiteShift
