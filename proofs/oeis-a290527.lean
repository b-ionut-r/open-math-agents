import OMAStatements.S_oeis_a290527
open OMA.S_oeis_a290527 PowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290527.main) := fun ⟨hg, _, _, hr⟩ => by
  rw [show mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 - 2 * X ^ 2)) =
    mk (fun n => (a n : ℤ)) - 2 * (X ^ 1 * mk (fun n => (a n : ℤ))) - 3 * (X ^ 2 * mk (fun n => (a n : ℤ))) + 6 * (X ^ 3 * mk (fun n => (a n : ℤ))) + 2 * (X ^ 4 * mk (fun n => (a n : ℤ))) - 4 * (X ^ 5 * mk (fun n => (a n : ℤ))) by ring] at hg
  have h := congrArg (coeff 6) hg
  simp only [← map_ofNat (C (R := ℤ)), map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow,
    coeff_X, coeff_one, coeff_mk] at h
  have := hr 6 (by norm_num)
  norm_num at h this
  linarith
