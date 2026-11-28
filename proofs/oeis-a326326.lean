import OMAStatements.S_oeis_a326326
open OMA.S_oeis_a326326 Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a326326.main := fun n k _ => by
  have c (j : ℕ) : ∀ k, (ascPochhammer ℕ j).coeff k = Nat.stirlingFirst j k := by
    induction j with
    | zero => rintro (_ | k) <;> simp [coeff_one]
    | succ j ih =>
      rintro (_ | k) <;> rw [ascPochhammer_succ_right, mul_add, coeff_add, coeff_mul_natCast]
      · rw [coeff_mul_X_zero, ih]
        cases j <;> simp [Nat.stirlingFirst]
      · rw [coeff_mul_X, ih, ih, Nat.stirlingFirst_succ_succ, Nat.cast_id]
        ring
  rw [T, finsetSum_coeff]
  exact Finset.sum_congr rfl fun j _ => c j k
