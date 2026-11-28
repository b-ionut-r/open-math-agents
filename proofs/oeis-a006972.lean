import OMAStatements.S_oeis_a006972

theorem OMA.solution : type_of% @OMA.S_oeis_a006972.main :=
    fun p q r a b c d hp hq hr _ _ _ hpq hpr hqr ha hb hc _ hdiv => by
  have x := hp.two_le; have y := hq.two_le; have z := hr.two_le
  refine ⟨Nat.squarefree_mul_iff.2 ⟨Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).2 hpr)
    ((Nat.coprime_primes hq hr).2 hqr), Nat.squarefree_mul_iff.2 ⟨(Nat.coprime_primes hp hq).2 hpq,
    hp.squarefree, hq.squarefree⟩, hr.squarefree⟩, by nlinarith [Nat.mul_le_mul (Nat.mul_le_mul x y) z],
    Nat.not_prime_mul (fun h => by nlinarith [Nat.mul_le_mul x y]) hr.one_lt.ne', fun s hs hsd => ?_⟩
  rcases hs.dvd_mul.1 hsd with h | h
  · rcases hs.dvd_mul.1 h with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hs hp).1 h, ha]; exact (Dvd.intro (b * c) (by ring)).trans hdiv
    · rw [(Nat.prime_dvd_prime_iff_eq hs hq).1 h, hb]; exact (Dvd.intro (a * c) (by ring)).trans hdiv
  · rw [(Nat.prime_dvd_prime_iff_eq hs hr).1 h, hc]; exact (Dvd.intro (a * b) (by ring)).trans hdiv
