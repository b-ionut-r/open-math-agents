import OMAStatements.S_oeis_a009191

theorem OMA.solution : type_of% @OMA.S_oeis_a009191.main := fun k hk => by
  obtain ⟨p, hpk, hp⟩ := Nat.exists_infinite_primes (k + 1)
  have hc := Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 hk.ne'⟩
  have := Nat.card_divisors_le_self k
  refine ⟨k * p ^ (k - 1), ?_⟩
  unfold OMA.S_oeis_a009191.a
  rw [((hp.coprime_iff_not_dvd.2 fun h => ?_).symm.pow_right _).card_divisors_mul,
    Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, Nat.sub_add_cancel hk,
    mul_comm _ k, Nat.gcd_mul_left, ((hp.coprime_iff_not_dvd.2 fun h => ?_).pow_left _).gcd_eq_one,
    mul_one]
  · have := Nat.le_of_dvd hc h; omega
  · have := Nat.le_of_dvd hk h; omega
