import OMAStatements.S_oeis_a290525
open OMA.S_oeis_a290525 PowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290525.main) := fun ⟨hg, hr⟩ => by
  rw [show mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 - 10 * X ^ 2)) =
    mk (fun n => (a n : ℤ)) - 10 * (X ^ 1 * mk (fun n => (a n : ℤ))) - 11 * (X ^ 2 * mk (fun n => (a n : ℤ))) + 110 * (X ^ 3 * mk (fun n => (a n : ℤ))) + 10 * (X ^ 4 * mk (fun n => (a n : ℤ))) - 100 * (X ^ 5 * mk (fun n => (a n : ℤ))) by ring] at hg
  have h := congrArg (coeff 6) hg
  simp only [← map_ofNat (C (R := ℤ)), map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow,
    coeff_X, coeff_one, coeff_mk] at h
  have := hr 6 (by norm_num)
  norm_num at h this
  linarith
