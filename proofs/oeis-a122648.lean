import OMAStatements.S_oeis_a122648

open PowerSeries OMA.S_oeis_a122648 in
theorem OMA.solution : type_of% @OMA.S_oeis_a122648.main := by
  have hE : d⁄dX ℚ E = 2 * X * E := by
    rw [E, derivative_subst (.of_constantCoeff_zero' (by simp)), derivative_exp]
    simp [Derivation.leibniz_pow]
    ring
  have hH : d⁄dX ℚ H = 2 * H := by
    rw [H, derivative_subst (.of_constantCoeff_zero' (by simp)), derivative_exp]
    simp
    rw [map_ofNat]
    ring
  have h1 : d⁄dX ℚ egf = (2 * X + 2) * egf - E := by
    simp [egf, hE, hH, ← map_ofNat C]
    have hc : C (2 : ℚ)⁻¹ * C 2 = 1 := by rw [← map_mul]; norm_num
    linear_combination -E * hc
  have h2 := congrArg (d⁄dX ℚ) h1
  simp [hE, ← map_ofNat C] at h2
  have h3 : d⁄dX ℚ (d⁄dX ℚ egf) = (4 * X + 2) * d⁄dX ℚ egf + (2 - 4 * X - 4 * X ^ 2) * egf := by
    linear_combination (norm := (simp only [map_ofNat]; ring)) h2 - 2 * X * h1
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have := congrArg (coeff (k + 2)) h3
  simp [← map_ofNat C, coeff_C_mul, coeff_X_pow_mul', coeff_derivative, add_mul, sub_mul,
    mul_assoc] at this
  simp only [a, Nat.factorial_succ, show k + 4 - 1 = k + 3 by omega,
    show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega, Nat.add_sub_cancel]
  push_cast at this ⊢
  linear_combination ((k : ℚ) + 2) * (k + 1) * k.factorial * this
