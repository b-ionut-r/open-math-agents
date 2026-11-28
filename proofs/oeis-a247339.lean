import OMAStatements.S_oeis_a247339

theorem OMA.solution : type_of% @OMA.S_oeis_a247339.main := by
  intro n hn
  set p := Nat.minFac (n ^ 2 + 1)
  have hp : p.Prime := Nat.minFac_prime (by nlinarith)
  have hpd : p ∣ n ^ 2 + 1 := Nat.minFac_dvd _
  have hr := Nat.mod_lt n hp.pos
  have := Nat.mod_le n p
  have : n % p ≠ 0 := fun h => hp.one_lt.ne'
    (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_pow (Nat.dvd_of_mod_eq_zero h) two_ne_zero)).1 hpd))
  have h0 : (n : ZMod p) ^ 2 + 1 = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 hpd
  obtain ⟨m, h1, h2, h3, hd⟩ : ∃ m, 1 ≤ m ∧ m ≤ n ∧ 2 * m ≤ p ∧ p ∣ m ^ 2 + 1 := by
    rcases le_or_gt (2 * (n % p)) p with h | h
    · refine ⟨n % p, by omega, by omega, h, (ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
      push_cast; rwa [ZMod.natCast_mod]
    · refine ⟨p - n % p, by omega, by omega, by omega, (ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
      push_cast [Nat.cast_sub hr.le]; simpa [neg_sq] using h0
  refine ⟨m, h1, h2, le_antisymm (Finset.sup_le fun q hq => ?_)
    (Finset.le_sup (f := id) (hp.mem_primeFactors hd (by positivity)))⟩
  obtain ⟨hq, hqd, -⟩ := Nat.mem_primeFactors.1 hq
  by_contra hlt
  have := Nat.le_of_dvd (by positivity)
    (((Nat.coprime_primes hp hq).2 (by simp at hlt; omega)).mul_dvd_of_dvd_of_dvd hd hqd)
  have : 4 * m ^ 2 ≤ p ^ 2 := by nlinarith
  simp at hlt
  nlinarith
