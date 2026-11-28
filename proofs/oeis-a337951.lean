import OMAStatements.S_oeis_a337951

open OMA.S_oeis_a337951 in
theorem OMA.solution : type_of% @OMA.S_oeis_a337951.main := by
  have p (k : ℕ) : 4 ^ k % 5 = if k % 2 = 0 then 1 else 4 := by
    conv_lhs => rw [← Nat.mod_add_div k 2, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (4 ^ 2)]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
  have t (m : ℕ) : m * (m + 1) / 2 % 2 = if m % 4 = 0 ∨ m % 4 = 3 then 0 else 1 := by
    induction m using Nat.strong_induction_on with | _ m ih =>
    rcases lt_or_ge m 4 with h | h
    · interval_cases m <;> rfl
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
    have := ih k (by omega)
    rw [show (k + 4) * (k + 4 + 1) = k * (k + 1) + 2 * (4 * k + 10) by ring, Nat.add_mul_div_left _ _ two_pos]
    split_ifs at * <;> omega
  intro n
  simp only [a, Nat.ModEq]
  refine ⟨?_, ?_, ?_⟩ <;> rw [if_neg (by omega)]
  · rw [show (2 * n + 1) * (2 * n + 1 - 1) = 2 * n * (2 * n + 1) by rw [Nat.add_sub_cancel]; ring]
    rw [Nat.add_mod, p, p, t, t]
    split_ifs <;> simp_all <;> omega
  · rw [show (4 * n + 2) * (4 * n + 2 - 1) = (4 * n + 1) * (4 * n + 1 + 1) by rw [show 4 * n + 2 - 1 = 4 * n + 1 by omega]; ring]
    rw [Nat.add_mod, p, p, t, t]
    split_ifs <;> simp_all
  · rw [show (4 * n + 4) * (4 * n + 4 - 1) = (4 * n + 3) * (4 * n + 3 + 1) by rw [show 4 * n + 4 - 1 = 4 * n + 3 by omega]; ring]
    rw [Nat.add_mod, p, p, t, t]
    split_ifs <;> simp_all
