import OMAStatements.S_oeis_a337949

open OMA.S_oeis_a337949 in
theorem OMA.solution : type_of% @OMA.S_oeis_a337949.main := by
  have p (k : ℕ) : 2 ^ k % 3 = 1 + k % 2 := by
    rw [← Nat.mod_add_div k 2, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, Nat.pow_mod]
  intro n
  refine ⟨?_, ?_, ?_⟩ <;> rw [a, if_neg (by omega), Nat.add_mod, p, p] <;> simp only [Nat.add_sub_cancel, Nat.reduceSubDiff] <;>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> ring_nf <;> omega
