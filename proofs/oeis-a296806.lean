import OMAStatements.S_oeis_a296806
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a296806.main) := fun h => by
  obtain ⟨q, hq, n, hn⟩ := (h 1777796 (by norm_num)).nonempty
  have := Nat.two_pow_pos n
  obtain rfl : q = 3555593 + 2 ^ n := by omega
  obtain ⟨P, hP, d⟩ := (by decide : ∀ r < 24, ∃ P ∈ [3, 5, 7, 13, 17, 241], (3555593 + 2 ^ r) % P = 0)
    (n % 24) (Nat.mod_lt n (by norm_num))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  have e : 2 ^ 24 ≡ 1 [MOD P] := by rcases hP with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have := ((e.pow (n / 24)).mul_right (2 ^ (n % 24))).add_left 3555593
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at this
  rcases hq.eq_one_or_self_of_dvd P (Nat.dvd_of_mod_eq_zero (Eq.trans this d)) with h | h <;> omega
