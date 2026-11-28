import OMAStatements.S_oeis_a079291
open OMA.S_oeis_a079291
theorem OMA.solution : type_of% @OMA.S_oeis_a079291.main := by
  have r (n : ℕ) : A (n + 1) = A n + 2 * P n ∧ P (n + 1) = A n + P n := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih => exact ⟨by rw [A]; omega, by rw [P]; omega⟩
  have p (n : ℕ) : (A n : ℤ) ^ 2 - 2 * P n ^ 2 = (-1) ^ n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [(r n).1, (r n).2]; push_cast; linear_combination -ih
  refine fun n _ => ⟨fun h => ⟨n, ?_⟩, fun h => ⟨n, ?_⟩⟩ <;> have := p n <;> rw [h.neg_one_pow] at this
  · have : A n ^ 2 = 2 * P n ^ 2 + 1 := by zify; linarith
    omega
  · have : A n ^ 2 + 1 = 2 * P n ^ 2 := by zify; linarith
    omega
