import OMAStatements.S_oeis_a378616

open OMA.S_oeis_a378616 in
theorem OMA.solution : type_of% @OMA.S_oeis_a378616.main := by
  intro n hn
  have hp : (prime n).Prime := Nat.prime_nth_prime _
  have h2 := hp.two_le
  rw [a, Nat.findGreatest_eq_iff, InA159611]
  constructor
  · rintro ⟨-, h, -⟩ ⟨-, m, hm⟩
    exact h (by omega) ((isPrimePow_nat_iff _).2 ⟨2, 2 ^ m, Nat.prime_two, by positivity, by omega⟩)
  intro h
  refine ⟨by omega, fun _ hh => h ⟨hn, ?_⟩, fun k _ _ => by rw [show k = prime n by omega]; exact not_not.2 hp.isPrimePow⟩
  obtain ⟨r, k, hr, hk, e⟩ := (isPrimePow_nat_iff _).1 hh
  have := Nat.one_lt_pow hk.ne' hr.one_lt
  rcases hp.eq_two_or_odd with h' | h'
  · omega
  obtain rfl := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).1 (Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ r ^ k by omega))).symm
  obtain ⟨m, rfl⟩ := Nat.pow_of_pow_add_prime (by norm_num) hk.ne' (show (2 ^ k + 1).Prime by rwa [e, Nat.sub_add_cancel (by omega)])
  exact ⟨m, by omega⟩
