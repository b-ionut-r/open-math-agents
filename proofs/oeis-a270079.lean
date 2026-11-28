import OMAStatements.S_oeis_a270079
open OMA.S_oeis_a270079 PowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270079.main) := fun ⟨hr, hg⟩ => by
  rw [show mk a * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2)) =
    mk a - X ^ 1 * mk a - X ^ 2 * mk a + X ^ 3 * mk a - X ^ 4 * mk a + X ^ 5 * mk a + X ^ 6 * mk a - X ^ 7 * mk a by ring] at hg
  have h := congrArg (coeff 12) hg
  simp only [← map_ofNat (C (R := ℤ)), map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow,
    coeff_X, coeff_one, coeff_mk] at h
  have := hr 12 (by norm_num)
  norm_num at h this
  linarith
