import OMAStatements.S_oeis_a332446
open OMA.S_oeis_a332446

theorem OMA.solution : type_of% @OMA.S_oeis_a332446.main := fun p hp h3 => by
  have e (n : ℕ) : A087808 (2 * n) = 2 * A087808 n := by
    rcases n with _ | n
    · rw [A087808]; simp
    rw [A087808, dif_neg (by omega), if_pos (by omega), show 2 * (n + 1) / 2 = n + 1 by omega]
  have o (n : ℕ) : A087808 (2 * n + 1) = A087808 n + 1 := by
    rw [A087808, dif_neg (by omega), if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
  refine ⟨hp.pos, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, p = 8 * m + 3 := ⟨p / 8, by omega⟩
  rw [hp.divisors, Finset.sum_pair hp.one_lt.ne, show 1 + (8 * m + 3) = 2 * (2 * (2 * m + 1)) by ring,
    show 2 * (8 * m + 3) = 2 * (2 * (2 * (2 * m) + 1) + 1) by ring]
  simp only [e, o]
  ring
