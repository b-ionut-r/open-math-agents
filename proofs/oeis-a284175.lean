import OMAStatements.S_oeis_a284175
open OMA.S_oeis_a284175 PowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284175.main) := fun ⟨hg, hr⟩ => by
  rw [show mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2) * (1 + 10000 * X ^ 4)) =
    mk a - X ^ 2 * mk a - 100000000 * (X ^ 8 * mk a) + 100000000 * (X ^ 10 * mk a) by ring] at hg
  have h := congrArg (coeff 17) hg
  simp only [← map_ofNat (C (R := ℤ)), map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow,
    coeff_X, coeff_one, coeff_mk] at h
  have := hr 17 (by norm_num)
  norm_num at h this
  linarith
