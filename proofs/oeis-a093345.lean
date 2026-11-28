import OMAStatements.S_oeis_a093345

open OMA.S_oeis_a093345 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a093345.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, Nat.add_sub_cancel]
  simp only [a, sum_Icc_succ_top, le_add_iff_nonneg_left, zero_le, sum_range_succ,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring
