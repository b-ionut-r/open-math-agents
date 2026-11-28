import OMAStatements.S_oeis_a233656

open OMA.S_oeis_a233656 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233656.main := by
  have c (n : ℕ) : 2 * a n = 1 + 3 ^ n + 2 * n := by
    induction n with
    | zero => simp [a]
    | succ n ih => simp only [a]; push_cast; linear_combination 3 * ih
  refine ⟨fun n => ?_, by decide⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 20 with h | h
    · interval_cases n <;> simp [a, pattern]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 20 := ⟨n - 20, by omega⟩
    have h1 := c (m + 20)
    have h2 := c m
    rw [pow_add] at h1
    push_cast at h1
    rw [Nat.add_mod_right, ← ih m (by omega)]
    omega
