import OMAStatements.S_oeis_a059304
open OMA.S_oeis_a059304 Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a059304.main := fun n => by
  have h : (∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1), ((n.choose j * n.choose k : ℕ) : ℕ[X]) * (1 + X) ^ (j + k))
      = (X + C 2) ^ (2 * n) := by
    rw [two_mul, pow_add, show (X + C 2 : ℕ[X]) = 1 + X + 1 by rw [map_ofNat C 2]; ring, add_pow, sum_mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have h := congrArg (coeff · n) h
  simp only [finsetSum_coeff, coeff_natCast_mul, coeff_one_add_X_pow, coeff_X_add_C_pow, Nat.cast_id] at h
  rw [a, h, show 2 * n - n = n by omega, ← Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega),
    show 2 * n - n = n by omega]
  exact Nat.div_eq_of_eq_mul_left (by positivity) (by ring)
