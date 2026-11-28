import OMAStatements.S_oeis_a180195
import Mathlib

open OMA.S_oeis_a180195 in
theorem OMA.solution : type_of% @OMA.S_oeis_a180195.main := by
  have d (n : ℕ) : a (n + 1) + a n = b (n + 1) := by
    simp only [a, Finset.sum_range_succ, pow_succ]
    rcases neg_one_pow_eq_or ℤ n with h | h <;> simp [h] <;> ring
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h2 := d (m + 2)
  have h1 := d (m + 1)
  have h0 := d m
  simp only [b, Nat.add_sub_cancel, Nat.factorial_succ] at h0 h1 h2
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega]
  push_cast at *
  linear_combination h2 - ((m : ℤ) + 5) * h1 + ((m : ℤ) + 1) * h0
