import OMAStatements.S_oeis_a136809
open OMA.S_oeis_a136809 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a136809.main) := by
  intro H
  have s : ∀ N B, N < 10 ^ B → (∀ i < B, digit N i ≤ 3) → ∀ i, digit N i ≤ 3 := fun N B h l i => by
    by_cases hi : i < B
    · exact l i hi
    · simp [digit, Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))]
  exact (H 110010000010100001010000010011 ⟨s _ 30 (by norm_num) (by decide +kernel),
    s _ 60 (by norm_num) (by decide +kernel)⟩).2.2 ⟨0, 2, 28, by decide +kernel⟩
