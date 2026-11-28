import OMAStatements.S_oeis_a264745
open PowerSeries OMA.S_oeis_a264745 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a264745.main) := by
  intro h
  have := congrArg (coeff 2) (h 1 le_rfl)
  rw [mul_assoc] at this
  simp [mul_add, mul_sub, coeff_succ_X_mul, mul_left_comm _ (C _), coeff_mul_X_pow', coeff_C_mul,
    coeff_X, A, A001566, Nat.fib_add_two] at this
  norm_num at this
