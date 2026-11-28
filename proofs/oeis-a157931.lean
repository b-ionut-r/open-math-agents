import OMAStatements.S_oeis_a157931
open OMA.S_oeis_a157931
theorem OMA.solution : type_of% @OMA.S_oeis_a157931.main := by
  have o (n : ℕ) (hn : Odd n) : IsSumTwoPrimes n ↔ (n - 2).Prime := ⟨fun ⟨p, q, hp, hq, h⟩ => by
    rcases hp.eq_two_or_odd' with rfl | ⟨a, rfl⟩
    · rwa [show n - 2 = q by omega]
    rcases hq.eq_two_or_odd' with rfl | ⟨b, rfl⟩
    · rwa [show n - 2 = 2 * a + 1 by omega]
    obtain ⟨c, rfl⟩ := hn
    omega, fun h => ⟨n - 2, 2, h, Nat.prime_two, by have := h.two_le; omega⟩⟩
  refine ⟨o, fun hG n => ⟨fun ⟨hs, hp⟩ => ⟨hp, (Nat.even_or_odd n).imp_right fun ho =>
    ⟨n - 2, (o n ho).1 hs, by have := ((o n ho).1 hs).two_le; omega⟩⟩, ?_⟩⟩
  rintro ⟨hp, he | ⟨p, hpp, rfl⟩⟩
  · exact ⟨hG n (by obtain ⟨p, q, h1, h2, rfl⟩ := hp; nlinarith [h1.two_le, h2.two_le]) he, hp⟩
  · exact ⟨⟨p, 2, hpp, Nat.prime_two, rfl⟩, hp⟩
