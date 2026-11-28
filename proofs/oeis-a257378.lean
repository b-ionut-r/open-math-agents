import OMAStatements.S_oeis_a257378

theorem OMA.solution : type_of% @OMA.S_oeis_a257378.main := fun n hn => by
  have h0 : 0 < n * 2 ^ n := by positivity
  obtain ⟨m, hm⟩ : 2 ∣ n * 2 ^ n := (dvd_pow_self 2 (by omega)).mul_left n
  simp only [mul_assoc, hm] at *
  have : NeZero (2 * (2 * m)) := ⟨by omega⟩
  have h2 : Nat.Coprime (2 * m + 1) 2 := by rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]; omega
  have h3 : Nat.Coprime (2 * m + 1) m := by
    rw [add_comm, mul_comm]; exact (Nat.coprime_add_mul_left_left 1 m 2).2 (Nat.coprime_one_left m)
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime _ _).2 (h2.mul_right (h2.mul_right h3))) 0
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (a := 2 * m + 1) (by omega)] at hmod
  refine ⟨2 * (p / (2 * (2 * m))) + 1, ⟨_, rfl⟩, ?_⟩
  have := Nat.div_add_mod p (2 * (2 * m))
  rwa [show (2 * (p / (2 * (2 * m))) + 1) * (2 * m) + 1 = p by rw [hmod] at this; linarith]
