import OMAStatements.S_oeis_a272566
open OMA.S_oeis_a272566 PowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a272566.main) := fun ⟨_, _, _, hr, hg⟩ => by
  rw [show mk a * ((1 - X) ^ 4 * (1 + X) ^ 3) =
    mk a - X ^ 1 * mk a - 3 * (X ^ 2 * mk a) + 3 * (X ^ 3 * mk a) + 3 * (X ^ 4 * mk a) - 3 * (X ^ 5 * mk a) - X ^ 6 * mk a + X ^ 7 * mk a by ring] at hg
  have h := congrArg (coeff 11) hg
  simp only [← map_ofNat (C (R := ℤ)), map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow,
    coeff_X, coeff_one, coeff_mk] at h
  have := hr 11 (by norm_num)
  norm_num at h this
  linarith
