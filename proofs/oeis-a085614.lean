import OMAStatements.S_oeis_a085614
open OMA.S_oeis_a085614
theorem OMA.solution : type_of% @OMA.S_oeis_a085614.main := by
  have t (k : ℕ) : ((k : ℚ) + 3) * (k + 2) * a (k + 3) = 12 * (3 * k + 4) * (3 * k + 2) * a (k + 1) := by
    simp only [a, show k + 3 - 1 = k + 2 by omega, show 3 * (k + 2) = 3 * k + 2 + 2 + 2 by omega,
      Nat.doubleFactorial_add_two, Nat.factorial_succ, Nat.add_sub_cancel, pow_succ]
    push_cast
    field
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := t (m + 1)
  have g := t m
  simp only [show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega,
    show m + 4 - 1 = m + 3 by omega, add_assoc, Nat.reduceAdd] at *
  push_cast at *
  linear_combination h + g
