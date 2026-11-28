import OMAStatements.S_oeis_a102239
import Mathlib

open OMA.S_oeis_a102239

theorem OMA.solution : type_of% @OMA.S_oeis_a102239.main := by
  have h (n) : s (n + 1) = s n * 5 + 1 := by
    simp [s, Finset.sum_range_succ' _ (n + 1), pow_succ, ← Finset.sum_mul]
  intro n
  simp only [a, show n + 2 = n + 1 + 1 by rfl, h]
  rcases Nat.even_or_odd (s n) with ⟨k, e⟩ | ⟨k, e⟩ <;> rw [e] <;> omega
