import OMAStatements.S_oeis_a121757
open OMA.S_oeis_a121757
theorem OMA.solution : type_of% @OMA.S_oeis_a121757.main := by
  intro n
  induction n with
  | zero => intro k hk; obtain rfl : k = 0 := by omega
            decide
  | succ n ih =>
    rintro (_ | j) hk
    · simp [D, a]
    rw [D, if_neg (by omega)]
    rcases (by omega : j < n ∨ j = n) with h | rfl
    · rw [if_neg (by omega), Nat.add_sub_cancel, ← ih j (by omega), ← ih (j + 1) h]
      simp only [a, Nat.choose_succ_succ', Nat.factorial_succ (j + 1)]
      ring
    · simp [a]
