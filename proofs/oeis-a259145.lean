import OMAStatements.S_oeis_a259145
theorem OMA.solution : type_of% @OMA.S_oeis_a259145.main := fun k hp => by
  by_contra hc
  obtain ⟨p, pp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
  have := Nat.totient_le k
  have := (Nat.prime_dvd_prime_iff_eq pp hp).1 (Nat.dvd_sub (dvd_pow h1 two_ne_zero) h2)
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; norm_num at hp)) h1
  have : k ^ 2 ≤ 2 * k := by omega
  have : k ≤ 2 := by nlinarith
  interval_cases k <;> simp_all [Nat.not_prime_zero]
