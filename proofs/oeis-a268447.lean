import OMAStatements.S_oeis_a268447
import Mathlib

open OMA.S_oeis_a268447 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268447.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  simp only [a, show m + 9 - 1 = m + 8 by omega, show m + 9 - 8 = m + 1 by omega,
    show m + 8 - 8 = m by omega, show 2 * (m + 9) + 1 = 2 * (m + 8) + 1 + 1 + 1 by ring,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring
