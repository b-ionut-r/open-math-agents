import OMAStatements.S_oeis_a049425

open PowerSeries OMA.S_oeis_a049425 in
theorem OMA.solution : type_of% @OMA.S_oeis_a049425.main := by
  have h : d⁄dX ℚ series = series * (1 + 2 * X + X ^ 2) := by
    rw [series, derivative_subst (.of_constantCoeff_zero' (by simp [parameter])), derivative_exp]
    simp [parameter, Derivation.leibniz_pow, ← map_ofNat C]
    left; rw [← mul_assoc, ← map_mul]; norm_num
  intro n
  have := congrArg (coeff (n + 2)) h
  simp [coeff_derivative, mul_add, coeff_mul_X_pow', ← mul_assoc, ← map_ofNat C, coeff_mul_C] at this
  simp only [a, Nat.factorial_succ]
  push_cast at this ⊢
  linear_combination ((n : ℚ) + 2) * (n + 1) * n.factorial * this
