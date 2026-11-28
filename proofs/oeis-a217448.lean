import OMAStatements.S_oeis_a217448

theorem OMA.solution : type_of% @OMA.S_oeis_a217448.main := fun n hn => by
  have d (q k : ℕ) (h : q ∣ k) : q ∣ 1 + (n + k) ^ 2 ↔ q ∣ 1 + n ^ 2 := by
    obtain ⟨t, rfl⟩ := h
    rw [show 1 + (n + q * t) ^ 2 = 1 + n ^ 2 + q * (2 * n * t + q * t ^ 2) by ring,
      Nat.dvd_add_left (dvd_mul_right _ _)]
  set p := (1 + n ^ 2).minFac
  have hp : p.Prime := Nat.minFac_prime (by have := pow_pos hn 2; omega)
  refine ⟨p.factorial, p.factorial_pos, ?_⟩
  have h := (d p _ (Nat.dvd_factorial hp.pos le_rfl)).2 (Nat.minFac_dvd _)
  have hq := Nat.minFac_prime fun e => hp.one_lt.ne' (Nat.dvd_one.1 (e ▸ h))
  have := Nat.minFac_le_of_dvd hp.two_le h
  have := Nat.minFac_le_of_dvd hq.two_le ((d _ _ (Nat.dvd_factorial hq.pos this)).1 (Nat.minFac_dvd _))
  omega
