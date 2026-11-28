import OMAStatements.S_oeis_a002867
open OMA.S_oeis_a002867

theorem OMA.solution : type_of% @OMA.S_oeis_a002867.main := fun n hn => by
  have o (k : ℕ) : a (2 * k + 1) = 2 * (2 * k + 1) * a (2 * k) := by
    have := Nat.choose_mul_succ_eq (2 * k) k
    rw [show 2 * k + 1 - k = k + 1 by omega] at this
    unfold a
    rw [show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega, Nat.factorial_succ (2 * k + 1)]
    linear_combination 2 * (2 * k + 1).factorial * this.symm
  have e (k : ℕ) : a (2 * k + 2) = 2 * (2 * k + 3) * a (2 * k + 1) := by
    unfold a
    rw [show (2 * k + 2) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega,
      Nat.choose_succ_succ', Nat.choose_symm_half, Nat.factorial_succ (2 * k + 2)]
    ring
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 2 ∨ n = 2 * k + 3 := ⟨(n - 2) / 2, by omega⟩
  · rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, show 2 * k + 2 - 2 = 2 * k by omega, e, o]
    push_cast; ring
  · rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, show 2 * k + 3 - 2 = 2 * k + 1 by omega,
      show 2 * k + 3 = 2 * (k + 1) + 1 by ring, o, show 2 * (k + 1) = 2 * k + 2 by ring, e]
    push_cast; ring
