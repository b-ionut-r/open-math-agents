import OMAStatements.S_oeis_a167481
import Mathlib

open OMA.S_oeis_a167481 in
theorem OMA.solution : type_of% @OMA.S_oeis_a167481.main := by
  have s (n : ℕ) : a (n + 1) = -2 * a n + (2 * (n + 1)).choose (n + 1) := by
    unfold a
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.succ_sub (by simp at hk; omega), pow_succ]
    ring
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have c := congrArg (Nat.cast : ℕ → ℤ) (Nat.succ_mul_centralBinom_succ (m + 1))
  simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, s]
  simp only [Nat.centralBinom_eq_two_mul_choose] at c
  push_cast at c ⊢
  linear_combination c
