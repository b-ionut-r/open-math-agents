import OMAStatements.S_oeis_a066534
open OMA.S_oeis_a066534

theorem OMA.solution : type_of% @OMA.S_oeis_a066534.main := fun n hn => by
  have s (n : ℕ) : a (n + 1) = (n + 1) * a n + (n + 1) * 2 ^ n := by
    unfold a
    rw [Finset.sum_range_succ, Finset.mul_sum, Nat.factorial_succ, Nat.mul_div_assoc _ dvd_rfl,
      Nat.div_self n.factorial_pos, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun k hk => by
      rw [Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (Finset.mem_range.1 hk).le), mul_assoc])
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  show (a (m + 2 + 1) : ℤ) + _ * a (m + 2) + _ * a (m + 1) + _ * a m = 0
  rw [s, s, s]
  push_cast
  ring
