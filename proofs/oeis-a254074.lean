import OMAStatements.S_oeis_a254074

open OMA.S_oeis_a254074 in
theorem OMA.solution : type_of% @OMA.S_oeis_a254074.main := by
  rintro n ⟨⟨h5, -, hd⟩, -, -, hd2⟩ ⟨q, rfl⟩
  have h0 : 0 < 5 * q := Nat.pos_of_ne_zero (by rintro h; simp [h] at h5)
  have := hd (5 * q % 10) (by rw [Nat.digits_def' (by norm_num) h0]; simp)
  obtain ⟨r, rfl⟩ : ∃ r, q = 2 * r + 1 := ⟨q / 2, by omega⟩
  have := hd2 2 (by
    rw [show (5 * (2 * r + 1)) ^ 2 = 10 * (10 * (r ^ 2 + r) + 2) + 5 by ring,
      Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega)]
    simp only [List.mem_cons]; omega)
  omega
