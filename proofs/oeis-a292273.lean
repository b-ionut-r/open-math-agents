import OMAStatements.S_oeis_a292273

theorem OMA.solution : type_of% @OMA.S_oeis_a292273.main := by
  intro n hn
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r := ⟨n / 4, n % 4, by omega, by omega⟩
  have h0 : ArithmeticFunction.moebius (4 * q) = 0 :=
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun h => by simpa using h 2 ⟨q, by ring⟩
  interval_cases r <;> simp [OMA.S_oeis_a292273.a, pow_mul, h0, Complex.mul_re, pow_succ, Nat.odd_iff,
    Nat.add_mod] <;> omega
