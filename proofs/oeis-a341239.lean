import OMAStatements.S_oeis_a341239

open OMA.S_oeis_a341239 in
theorem OMA.solution : type_of% @OMA.S_oeis_a341239.main := by
  intro n hn
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := (Int.floor_le (√2 * n)).lt_of_ne ((irrational_sqrt_two.mul_natCast (by omega)).ne_int _).symm
  have h1 := Int.lt_floor_add_one (√2 * n)
  have h3 := Int.floor_le ((1 + √2) * ⌊√2 * n⌋)
  have h4 := Int.lt_floor_add_one ((1 + √2) * ⌊√2 * n⌋)
  have e : √2 * (√2 * n) = 2 * n := by rw [← mul_assoc, h2]
  simp only [a, r, s]
  generalize ⌊√2 * n⌋ = m at *
  generalize ⌊(1 + √2) * m⌋ = A at *
  have p : 0 < √2 := by positivity
  have k1 : ((A - m - 2 * n : ℤ) : ℝ) < 0 := by push_cast; nlinarith
  have k2 : (-3 : ℝ) < ((A - m - 2 * n : ℤ) : ℝ) := by push_cast; nlinarith
  have i1 : A - m - 2 * n < 0 := by exact_mod_cast k1
  have i2 : -3 < A - m - 2 * n := by exact_mod_cast k2
  have : ((A - m - 2 * n : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : A - m - 2 * n ≤ -1)
  have : (-2 : ℝ) ≤ ((A - m - 2 * n : ℤ) : ℝ) := by exact_mod_cast (by omega : -2 ≤ A - m - 2 * n)
  push_cast at *
  constructor <;> nlinarith
