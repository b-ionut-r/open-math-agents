import OMAStatements.S_oeis_a372430

open OMA.S_oeis_a372430 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a372430.main) := by
  intro h
  have c (n m : ℕ) (hn : n.Prime) (h : Nat.count Nat.Prime n = m) : Nat.nth Nat.Prime m = n :=
    h ▸ Nat.nth_count hn
  have := h (2 ^ 87 + 2 ^ 49) (by positivity) fun i ⟨hi, hb⟩ => ⟨hi, by
    have : i - 1 < 88 := by
      by_contra! hc
      rw [Nat.testBit_lt_two_pow ((show 2 ^ 87 + 2 ^ 49 < 2 ^ 88 by norm_num).trans_le
        (Nat.pow_le_pow_right (by norm_num) hc))] at hb
      simp at hb
    rcases (by decide +kernel : ∀ j < 88, (2 ^ 87 + 2 ^ 49 : ℕ).testBit j → j = 49 ∨ j = 87) _ this hb
      with h | h <;> rw [prime, h]
    · rw [c 229 49 (by norm_num) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)]; norm_num
    · rw [c 457 87 (by norm_num) (by rw [Nat.count_eq_card_filter_range]; decide +kernel)]; norm_num⟩
  norm_num at this
