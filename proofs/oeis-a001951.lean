import OMAStatements.S_oeis_a001951
open OMA.S_oeis_a001951
theorem OMA.solution : type_of% @OMA.S_oeis_a001951.main := fun n => ⟨n, by
  have h0 : 0 ≤ (n : ℝ) * √2 := by positivity
  have lo : (a n : ℝ) ≤ n * √2 := Nat.floor_le h0
  have hi : n * √2 < (a n : ℝ) + 1 := Nat.lt_floor_add_one _
  have s : ((n : ℝ) * √2) ^ 2 = 2 * n ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have : a n ^ 2 ≤ 2 * n ^ 2 := by exact_mod_cast (by nlinarith [(a n).cast_nonneg (α := ℝ)] : (a n : ℝ) ^ 2 ≤ 2 * n ^ 2)
  have : 2 * n ^ 2 < a n ^ 2 + 2 * a n + 1 := by exact_mod_cast (by nlinarith : 2 * (n : ℝ) ^ 2 < a n ^ 2 + 2 * a n + 1)
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self (a n)
  rw [abs_le, ← Nat.cast_pow, show a n * (a n + 1) = a n ^ 2 + a n by ring] at *
  omega⟩
