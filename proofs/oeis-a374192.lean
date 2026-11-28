import OMAStatements.S_oeis_a374192

open OMA.S_oeis_a374192 in
theorem OMA.solution : type_of% @OMA.S_oeis_a374192.main := by
  intro n hn
  induction n using Nat.strong_induction_on with | _ n ih =>
  rcases lt_or_ge n 4 with h | h
  · interval_cases n
    exacts [⟨0, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩]
  obtain ⟨j, h1, h2⟩ : ∃ j, 0 < step^[j] n ∧ step^[j] n < n := by
    by_cases a : n % 2 = 0
    · exact ⟨1, by simp [step, a]; omega⟩
    by_cases b : n % 3 = 0
    · by_cases c : (3 * n + 1) / 2 % 2 = 0
      · exact ⟨3, by simp [step, a, b, c, show (3 * n + 1) % 2 = 0 by omega]; omega⟩
      · exact ⟨4, by simp [step, a, b, c, show (3 * n + 1) % 2 = 0 by omega, show (3 * n + 1) / 2 % 3 ≠ 0 by omega,
          show ((3 * n + 1) / 2 + 1) % 2 = 0 by omega]; omega⟩
    · exact ⟨2, by simp [step, a, b, show (n + 1) % 2 = 0 by omega]; omega⟩
  obtain ⟨k, hk⟩ := ih _ h2 h1
  exact ⟨k + j, by rwa [Function.iterate_add_apply]⟩
