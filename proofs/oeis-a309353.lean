import OMAStatements.S_oeis_a309353

theorem OMA.solution : type_of% @OMA.S_oeis_a309353.main := fun m k hm hS => by
  have h1 := Finset.mem_image_of_mem Nat.totient (Nat.one_mem_divisors.2 (by omega : m ≠ 0))
  rw [hS] at h1
  have hk := (Nat.mem_divisors.1 h1).2
  obtain ⟨i, r, hr, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk
  obtain ⟨d, -, e⟩ := Finset.mem_image.1 (hS ▸ Nat.mem_divisors.2 ⟨dvd_mul_left r _, hk⟩)
  refine ⟨i, ?_⟩
  rcases Nat.lt_or_ge 2 d with h | h
  · exact absurd (e ▸ Nat.totient_even h) (Nat.not_even_iff_odd.2 hr)
  · clear hS h1
    interval_cases d <;> simp_all [Nat.odd_iff]
