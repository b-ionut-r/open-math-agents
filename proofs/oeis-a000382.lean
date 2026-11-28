import OMAStatements.S_oeis_a000382
theorem OMA.solution : type_of% @OMA.S_oeis_a000382.main := by
  have key (f : ℕ → ℤ × ℤ × ℤ × ℤ) (h0 : f 0 = (11, 7, 4, 2))
      (hs : ∀ k, f (k + 1) = (2 * (f k).1 - (f k).2.2.2, (f k).1, (f k).2.1, (f k).2.2.1)) (m) :
      (f (m + 6)).2.2.2 = (f (m + 5)).2.2.2 + (f (m + 4)).2.2.2 + (f (m + 3)).2.2.2 - 2 := by
    have I (k : ℕ) : (f k).1 - (f k).2.1 - (f k).2.2.1 - (f k).2.2.2 = -2 := by
      induction k with
      | zero => simp [h0]
      | succ k ih => rw [hs]; simp only; linarith
    simp only [hs]; linarith [I m]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  simp only [OMA.S_oeis_a000382.a]
  split_ifs <;> try omega
  exact key _ rfl (fun _ => rfl) m
