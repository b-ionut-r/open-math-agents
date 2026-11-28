import OMAStatements.S_oeis_a123167
open OMA.S_oeis_a123167

theorem OMA.solution : type_of% @OMA.S_oeis_a123167.main := fun n hn => by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    push_cast
    rw [show 4 / (2 * ((i : ℚ) + 1)) - 2 / (2 * ((i : ℚ) + 1)) ^ 2 =
      ((4 * i + 3 : ℤ) : ℚ) / ((2 * (i + 1) ^ 2 : ℤ) : ℚ) by push_cast; field_simp; ring,
      Rat.num_div_eq_of_coprime (by positivity : (0 : ℤ) < 2 * (i + 1) ^ 2) (Int.isCoprime_iff_gcd_eq_one.1
        (IsCoprime.mul_right (⟨1, -(2 * i + 1), by ring⟩ : IsCoprime (4 * (i : ℤ) + 3) 2)
          (IsCoprime.pow_right ⟨-1, 4, by ring⟩)))]
    unfold a; split_ifs <;> omega
  · push_cast
    rw [show 4 / (2 * (j : ℚ) + 1) - 2 / (2 * (j : ℚ) + 1) ^ 2 =
      ((8 * j + 2 : ℤ) : ℚ) / (((2 * j + 1) ^ 2 : ℤ) : ℚ) by push_cast; field_simp; ring,
      Rat.num_div_eq_of_coprime (by positivity : (0 : ℤ) < (2 * j + 1) ^ 2) (Int.isCoprime_iff_gcd_eq_one.1
        (IsCoprime.pow_right (⟨j, 1 - 4 * j, by ring⟩ : IsCoprime (8 * (j : ℤ) + 2) (2 * j + 1))))]
    unfold a; split_ifs <;> omega
