import OMAStatements.S_oeis_a054109
import Mathlib

open OMA.S_oeis_a054109 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a054109.main := fun n hn => by
  have ha (n : ℕ) : a (n + 1) + a n = b (n + 1) := by
    unfold a
    rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul, add_right_comm, ← sum_add_distrib, sum_eq_zero,
      zero_add]
    intro k hk
    rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 (mem_range.1 hk)), pow_succ]
    ring
  have h (n : ℕ) : 2 * b n = (n + 1).centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose, b, Nat.choose_symm_half, two_mul,
      show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.choose_succ_succ, Nat.choose_symm_half]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have := congrArg (Nat.cast : ℕ → ℤ) (Nat.succ_mul_centralBinom_succ (m + 1 + 1))
  rw [← h, ← h] at this
  rw [show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl]
  have e := ha (m + 1)
  push_cast at this e ⊢
  rw [show m + 2 = m + 1 + 1 from rfl] at this
  apply mul_left_cancel₀ (two_ne_zero' ℤ)
  linear_combination (2 * m + 6 : ℤ) * e - (8 * m + 20 : ℤ) * ha m + this
