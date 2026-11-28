import OMAStatements.S_oeis_a135659

theorem OMA.solution : type_of% @OMA.S_oeis_a135659.main := by
  rintro m hm ⟨p, rfl⟩ h
  obtain _ | _ | _ | p := p <;> try omega
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (n := p) (m := 2)
  have := hm.eq_one_or_self_of_dvd 3
  rw [show 2 ^ (p + 1 + 1 + 1) = 2 ^ p * 8 by ring] at *
  have : 2 ^ p % 3 = 1 := by omega
  exact ⟨(2 ^ p * 8 - 1) / 24, by unfold OMA.S_oeis_a135659.a; omega⟩
