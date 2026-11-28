import OMAStatements.S_oeis_a076771
theorem OMA.solution : type_of% @OMA.S_oeis_a076771.main := fun ⟨N, h⟩ => by
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
  obtain ⟨a, b, ha, -, hac, -, hb, -, hab, hs⟩ := h (2 * p) (by omega) ⟨p, by omega⟩
  obtain ⟨q, hq, hqa, hqb⟩ := Nat.Prime.not_coprime_iff_dvd.1 hab
  rcases hq.dvd_mul.1 (hs ▸ dvd_add hqa hqb) with h2 | h2
  · exact Nat.not_even_iff_odd.2 ha (even_iff_two_dvd.2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h2 ▸ hqa))
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).1 h2
  obtain ⟨u, rfl⟩ := hqa
  obtain ⟨v, rfl⟩ := hqb
  have : u + v = 2 := by nlinarith [hq.pos]
  rcases (by omega : u = 0 ∨ u = 1 ∨ v = 0) with rfl | rfl | rfl
  · simp at ha
  · exact hac (by simpa using hq)
  · omega
