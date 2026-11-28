import OMAStatements.S_oeis_a192924

open Polynomial OMA.S_oeis_a192924 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192924.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hm : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
  have h := congrArg (lcoeff ℤ 0 ∘ modByMonicHom (X ^ 2 - X - 1)) (show p (k + 4) + (2 * (-((k + 4 : ℕ) : ℤ) + 1)) • p (k + 3)
    + (((k + 4 : ℕ) : ℤ) ^ 2 - 3 * ((k + 4 : ℕ) : ℤ) - 1) • p (k + 2) + (3 * (((k + 4 : ℕ) : ℤ) - 2)) • p (k + 1) + p k
    = (X ^ 2 - X - 1) * ((X ^ 2 + X - 1) * p k) by
    simp only [p, smul_eq_C_mul, Nat.cast_add, Nat.cast_ofNat, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
      map_ofNat, map_natCast]
    ring)
  simp only [Function.comp, map_add, map_smul, modByMonicHom_apply, lcoeff_apply, smul_eq_mul,
    (modByMonic_eq_zero_iff_dvd hm).2 (dvd_mul_right _ _), map_zero] at h
  simpa [a] using h
