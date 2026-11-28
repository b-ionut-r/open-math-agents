import OMAStatements.S_oeis_a094303
open OMA.S_oeis_a094303

theorem OMA.solution : type_of% @OMA.S_oeis_a094303.main := fun n hn => by
  have c (m : ℕ) : companion (m + 1) = ((companion m).1 + (companion m).2, (companion m).1 * (companion m).2) := rfl
  have s (m : ℕ) : state (m + 1) = ((companion (m + 2)).2, (companion (m + 2)).1) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show state (m + 2) = ((state (m + 1)).1 * (state (m + 1)).2, (state (m + 1)).2 + (state (m + 1)).1)
        from rfl, c (m + 2), ih, Nat.mul_comm]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  show (state (m + 1)).1 = (companion (m + 3)).1 - (companion (m + 2)).1
  rw [s, c (m + 2), Nat.add_sub_cancel_left]
