import OMAStatements.S_oeis_a213382

theorem OMA.solution : type_of% @OMA.S_oeis_a213382.main := by
  rintro k (rfl | hk)
  · norm_num
  by_cases h : k ≤ 4
  · revert hk; interval_cases k <;> norm_num
  have := Fact.mk hk
  have e : 3 * k - 2 = (k - 1) * 3 + 1 := by omega
  refine Eq.trans ((Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes Nat.prime_three hk).2 (by omega))).1
    ⟨?_, ?_⟩) (Nat.mod_eq_of_lt (show 3 * k - 2 < 3 * k by omega))
  · have h1 : 3 * k - 2 ≡ 1 [MOD 3] := by simp [Nat.ModEq]; omega
    exact (h1.pow _).trans (by rw [one_pow]; exact h1.symm)
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, e, pow_succ, pow_mul,
      ZMod.pow_card_sub_one_eq_one, one_pow, one_mul]
    rw [Ne, ZMod.natCast_eq_zero_iff, ← e]
    exact fun h => by
      have := Nat.le_of_dvd two_pos (by simpa [show 3 * k - (3 * k - 2) = 2 by omega] using Nat.dvd_sub (dvd_mul_left k 3) h)
      omega
