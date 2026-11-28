import OMAStatements.S_oeis_a237274
open OMA.S_oeis_a237274

theorem OMA.solution : type_of% @OMA.S_oeis_a237274.main := fun n => by
  obtain ⟨r, q, hr, rfl⟩ : ∃ r q, r < 18 ∧ n = r + 18 * q :=
    ⟨_, _, Nat.mod_lt n (by norm_num), (Nat.mod_add_div n 18).symm⟩
  have : a (r + 18 * q) = a r := by
    show (5 + 3 * (-1 : ℤ) ^ (r + 18 * q) + 2 * ((r + 18 * q : ℕ) : ℤ) ^ 2) / 4 % 9 =
      (5 + 3 * (-1 : ℤ) ^ r + 2 * (r : ℤ) ^ 2) / 4 % 9
    rw [show (5 + 3 * (-1 : ℤ) ^ (r + 18 * q) + 2 * ((r + 18 * q : ℕ) : ℤ) ^ 2) =
      5 + 3 * (-1) ^ r + 2 * (r : ℤ) ^ 2 + 36 * (2 * r * q + 18 * q ^ 2) by rw [pow_add, pow_mul]; push_cast; ring]
    generalize 5 + 3 * (-1 : ℤ) ^ r + 2 * (r : ℤ) ^ 2 = N
    generalize 2 * (r : ℤ) * q + 18 * (q : ℤ) ^ 2 = M
    omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  interval_cases r <;> decide
