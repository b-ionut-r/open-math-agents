import OMAStatements.S_oeis_a208509
open OMA.S_oeis_a208509 Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a208509.main := by
  have h (m : ℕ) : ∀ k, (P m).1.coeff k = (if k = 0 then 1 else m.choose (2 * k) + (m + 1).choose (2 * k)) ∧
      (P m).2.coeff k = m.choose (2 * k + 1) + (m + 1).choose (2 * k + 1) := by
    induction m with
    | zero =>
      rintro (_ | k)
      · simp [P]
      · simp [P, coeff_one, Nat.choose_eq_zero_of_lt (show 0 < 2 * (k + 1) by omega), Nat.choose_eq_zero_of_lt (show 1 < 2 * (k + 1) by omega),
          Nat.choose_eq_zero_of_lt (show 1 < 2 * (k + 1) + 1 by omega)]
    | succ m ih =>
      rintro (_ | k) <;> simp only [P, coeff_add, coeff_one]
      · rw [(ih 0).1, (ih 0).2]
        simp
        omega
      · rw [coeff_X_mul, (ih (k + 1)).1, (ih (k + 1)).2, (ih k).2, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
        have := Nat.choose_succ_succ' m (2 * k + 1)
        have := Nat.choose_succ_succ' (m + 1) (2 * k + 1)
        have := Nat.choose_succ_succ' m (2 * k + 1 + 1)
        have := Nat.choose_succ_succ' (m + 1) (2 * k + 1 + 1)
        simp
        omega
  intro n k hn _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (h m k).2
