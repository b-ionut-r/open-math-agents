import OMAStatements.S_oeis_a330715

open OMA.S_oeis_a330715 in
theorem OMA.solution : type_of% @OMA.S_oeis_a330715.main := by
  have r (n : ℕ) : a (n + 4) = a (n + 3) % a (n + 1) + a (n + 2) + 1 := by rw [a]
  have key (k : ℕ) : a (2 * k + 6) = k ^ 2 + 3 ∧ a (2 * k + 7) = k ^ 2 + k + 4 ∧
      a (2 * k + 8) = (k + 1) ^ 2 + 3 ∧ a (2 * k + 9) = (k + 1) ^ 2 + (k + 1) + 4 := by
    induction k with
    | zero => simp [a]
    | succ k ih =>
      obtain ⟨-, h7, h8, h9⟩ := ih
      have h10 : a (2 * k + 6 + 4) = (k + 2) ^ 2 + 3 := by
        rw [r]; simp only [add_assoc, Nat.reduceAdd]
        rw [h9, h7, h8, show (k + 1) ^ 2 + (k + 1) + 4 = k ^ 2 + k + 4 + (2 * k + 2) by ring,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by nlinarith)]; ring
      have h11 : a (2 * k + 7 + 4) = (k + 2) ^ 2 + (k + 2) + 4 := by
        rw [r]; simp only [add_assoc, Nat.reduceAdd] at h10 ⊢
        rw [h10, h8, h9, show (k + 2) ^ 2 + 3 = (k + 1) ^ 2 + 3 + (2 * k + 3) by ring,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by nlinarith)]; ring
      simp only [mul_add_one, add_assoc, Nat.reduceAdd] at h10 h11 ⊢
      exact ⟨h8, h9, h10, h11⟩
  have cf (n : ℕ) (hn : 5 < n) : 8 * (a n : ℤ) = 99 - 3 * (-1 : ℤ) ^ n - 24 * (n : ℤ) + 2 * (n : ℤ) ^ 2 := by
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 6 ∨ n = 2 * k + 7 := ⟨(n - 6) / 2, by omega⟩
    · rw [(key k).1]; push_cast; simp [pow_succ, pow_mul]; ring
    · rw [(key k).2.1]; push_cast; simp [pow_succ, pow_mul]; ring
  refine ⟨fun n hn => ?_, cf⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  have := cf (m + 10) (by omega)
  have := cf (m + 9) (by omega)
  have := cf (m + 7) (by omega)
  have := cf (m + 6) (by omega)
  simp only [show m + 10 - 1 = m + 9 by omega, show m + 10 - 3 = m + 7 by omega,
    show m + 10 - 4 = m + 6 by omega]
  push_cast at *
  ring_nf at *
  linarith
