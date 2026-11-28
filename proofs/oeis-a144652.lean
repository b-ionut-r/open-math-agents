import OMAStatements.S_oeis_a144652
open OMA.S_oeis_a144652 in
theorem OMA.solution : type_of% @OMA.S_oeis_a144652.main := fun h hh H => by
  by_contra hp
  obtain ⟨q, hq⟩ := Nat.minFac_dvd (4 * h + 1)
  have l := (Nat.not_prime_iff_minFac_lt (by omega)).1 hp
  have t := (Nat.minFac_prime (show 4 * h + 1 ≠ 1 by omega)).two_le
  generalize (4 * h + 1).minFac = p at *
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := Nat.odd_mul.1 (by rw [← hq]; exact ⟨2 * h, by ring⟩ : Odd (p * q))
  rcases b with _ | b
  · simp at hq; omega
  have e : 4 * h + 1 = 4 * (a * (b + 1)) + 2 * a + 2 * (b + 1) + 1 := by rw [hq]; ring
  rcases le_total a (b + 1) with g | g
  · exact H ⟨b + 1, a, by omega, g, by simp only [T, show 2 * (b + 1) * a = 2 * (a * (b + 1)) by ring]; omega⟩
  · exact H ⟨a, b + 1, by omega, g, by simp only [T, show 2 * a * (b + 1) = 2 * (a * (b + 1)) by ring]; omega⟩
