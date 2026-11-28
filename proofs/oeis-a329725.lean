import OMAStatements.S_oeis_a329725
open OMA.S_oeis_a329725
theorem OMA.solution : type_of% @OMA.S_oeis_a329725.main := fun n hn => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : p (10 * m + 11) = p (10 * m + 10) := by
    simp [p, Nat.add_mod, Nat.add_div]
  rw [show 10 * (m + 1) + 1 = 10 * m + 9 + 2 by ring, a.eq_3, show 10 * m + 9 + 1 = 10 * m + 8 + 2 by ring,
    a.eq_3, show 10 * (m + 1) - 1 = 10 * m + 8 + 1 by omega]
  simp [this]
  ring
