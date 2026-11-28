import OMAStatements.S_oeis_a349509
open OMA.S_oeis_a349509
theorem OMA.solution : type_of% @OMA.S_oeis_a349509.main := fun n hn => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, (m + 1) ^ 3 = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
  set D := 2 * m ^ 2 + 2 * m + 1
  have k := Nat.choose_succ_right_eq (j + 3 * D) j
  rw [Nat.add_sub_cancel_left] at k
  have c : (m + 1).Coprime D := by rw [show D = 1 + (m + 1) * (2 * m) by ring]; simp
  obtain ⟨t, ht⟩ := (c.pow_left 3).dvd_of_dvd_mul_right
    (⟨(j + 3 * D).choose (j + 1), by rw [hj]; linarith⟩ : _ ∣ 3 * (j + 3 * D).choose j * D)
  unfold a
  rw [Nat.sub_eq_of_eq_add (by rw [hj]; ring : (m + 1) ^ 3 + 6 * (m + 1) ^ 2 + 2 = j + 3 * D + 6 * (m + 1)),
    Nat.sub_eq_of_eq_add hj, show (_ : ℚ) / _ = (t : ℤ) / (3 : ℤ) by
      rw [div_eq_div_iff (by positivity) (by norm_num)]; norm_cast; linarith]
  exact (Nat.dvd_prime Nat.prime_three).1 (by exact_mod_cast Rat.den_dvd t 3)
