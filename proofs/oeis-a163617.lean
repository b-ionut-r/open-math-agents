import OMAStatements.S_oeis_a163617

open OMA.S_oeis_a163617 in
theorem OMA.solution : type_of% @OMA.S_oeis_a163617.main := by
  have p (k : ℕ) : (-1 : ℤ) ^ k = 1 - 2 * (k % 2 : ℕ) := by
    rw [← Nat.mod_add_div k 2, pow_add, pow_mul]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  rcases n with _ | n
  · simp [a]
  have h := Nat.div_add_mod ((n + 1) ^^^ (n + 1) / 2) 2
  rw [Nat.xor_div_two, Nat.xor_mod_two_eq] at h
  have := ih ((n + 1) / 2) (by omega)
  rw [a]
  simp only [p] at this ⊢
  split_ifs <;> push_cast at * <;> omega
