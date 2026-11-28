import OMAStatements.S_oeis_a210196
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

open Polynomial OMA.S_oeis_a210196

private theorem eliminate_u (r : ℕ) : (2*X)*u (r+1)+1 = v (r+1)+2*X := by
  cases r with
  | zero => simp [u, v, add_comm]
  | succ r => rw [u, v]; ring

private theorem closed (r : ℕ) : v (r+1)+1 = 2*(1+2*X)^r := by
  induction r with
  | zero => simp [v]; norm_num
  | succ r ih =>
    calc
      v (r+2)+1 = (v (r+1)+1)*(1+2*X) := by
        rw [v]
        linear_combination eliminate_u r
      _ = _ := by rw [ih,pow_succ]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a210196.main := by
  rintro (_ | r) hn
  · omega
  have co (k : ℕ) : (v (r + 1)).coeff k + (if k = 0 then 1 else 0) = 2 * (2 ^ k * r.choose k) := by
    rw [← coeff_one, ← coeff_add, closed, coeff_ofNat_mul, add_comm, add_pow]
    simp_rw [finsetSum_coeff, one_pow, mul_one, mul_pow, show (2 : ℤ[X]) = C 2 from rfl, ← C_pow,
      ← C_eq_natCast, mul_comm _ (C _), ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · ring
    · simp [Nat.choose_eq_zero_of_lt (by simpa using h : r < k)]
  refine ⟨by have := co 0; simp at this; simp [T]; omega, fun k hk _ => ?_⟩
  have := co k
  simp only [hk.ne', if_false, add_zero] at this
  simp only [T, this, Nat.add_sub_cancel, pow_succ]
  ring
