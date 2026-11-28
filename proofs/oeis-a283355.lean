import OMAStatements.S_oeis_a283355
open OMA.S_oeis_a283355 PowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283355.main) := fun ⟨hg, _, hr⟩ => by
  rw [show mk a * ((1 - X) * (1 - 10 * X) * (1 + 10 * X)) =
    mk a - X ^ 1 * mk a - 100 * (X ^ 2 * mk a) + 100 * (X ^ 3 * mk a) by ring] at hg
  have h := congrArg (coeff 7) hg
  simp only [← map_ofNat (C (R := ℤ)), map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow,
    coeff_X, coeff_one, coeff_mk] at h
  have := hr 7 (by norm_num)
  norm_num at h this
  linarith
