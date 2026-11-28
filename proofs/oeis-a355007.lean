import OMAStatements.S_oeis_a355007
open OMA.S_oeis_a355007 Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a355007.main := fun n k hk hkn => by
  have c (q m : ℕ) : ∀ k, (∏ j ∈ Finset.Icc 1 m, (C (j : ℕ) + C q * X)).coeff k =
      q ^ k * Nat.stirlingFirst (m + 1) (k + 1) := by
    induction m with
    | zero => rintro (_ | k) <;> simp [coeff_one, Nat.stirlingFirst]
    | succ m ih =>
      rintro (_ | k) <;> rw [Finset.prod_Icc_succ_top (by omega), mul_add, coeff_add, ← mul_assoc, coeff_mul_C]
      · rw [coeff_mul_X_zero, ih, Nat.stirlingFirst_succ_succ (m + 1) 0]
        simp
        ring
      · rw [coeff_mul_X, coeff_mul_C, ih, ih, Nat.stirlingFirst_succ_succ (m + 1) (k + 1)]
        ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [T, A056856, Nat.add_sub_cancel, Nat.add_sub_cancel, c]
  ring
