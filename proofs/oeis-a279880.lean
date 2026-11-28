import OMAStatements.S_oeis_a279880
open OMA.S_oeis_a279880 PowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a279880.main) := fun ⟨hr, hg⟩ => by
  rw [show mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2)) =
    mk a - 7 * (X ^ 2 * mk a) + 14 * (X ^ 4 * mk a) - 8 * (X ^ 6 * mk a) by ring] at hg
  have h := congrArg (coeff 8) hg
  simp only [← map_ofNat (C (R := ℤ)), map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow,
    coeff_X, coeff_one, coeff_mk] at h
  have := hr 8 (by norm_num)
  norm_num at h this
  linarith
