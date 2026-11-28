import OMAStatements.S_oeis_a163250
open OMA.S_oeis_a163250

theorem OMA.solution : type_of% @OMA.S_oeis_a163250.main := fun n hn => by
  have b (n : ℕ) : n ^ 2 + 4 * n + 8 ≤ Nat.fib (n + 6) ∧
      (n + 1) ^ 2 + 4 * (n + 1) + 8 ≤ Nat.fib (n + 7) := by
    induction n with
    | zero => decide
    | succ n ih =>
      have : Nat.fib (n + 8) = Nat.fib (n + 6) + Nat.fib (n + 7) := Nat.fib_add_two
      exact ⟨ih.2, by show _ ≤ Nat.fib (n + 8); nlinarith⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  show a (m + 2) = (m + 1) ^ 2 + a (m + 1) + a m
  unfold a
  zify [(b m).1, (b (m + 1)).1, (b (m + 2)).1]
  rw [show Nat.fib (m + 2 + 6) = Nat.fib (m + 6) + Nat.fib (m + 1 + 6) from Nat.fib_add_two]
  push_cast
  ring
