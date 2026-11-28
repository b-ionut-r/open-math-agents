import OMAStatements.S_oeis_a157713
import Mathlib

open OMA.S_oeis_a157713 in
theorem OMA.solution : type_of% @OMA.S_oeis_a157713.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [a, a, show m + 2 - 1 = m + 1 by omega, show 2 * (m + 2) - 2 = 2 * m + 2 by omega,
    show 2 * (m + 1) - 2 = 2 * m by omega]
  simp [Nat.factorial_succ, mul_add]
  field_simp
  ring
