import OMAStatements.S_oeis_a286015
open OMA.S_oeis_a286015 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a286015.main := fun n hn => sum_congr rfl fun j _ => by
  have e (t : ℕ) : partTotal t (j + 1) = (j + 1) * t + firstRow (j + 1) := by
    simp [partTotal, firstRow, sum_add_distrib, Nat.mul_comm]
  have : 0 < firstRow (j + 1) := by simp [firstRow, sum_range_succ]
  simp only [e, entry]
  split_ifs with h
  · rw [sum_eq_single ((n - firstRow (j + 1)) / (j + 1)), if_pos (by rw [Nat.mul_div_cancel' h.2]; omega), add_comm]
    · exact fun t _ hne => if_neg fun ht => hne (by
        rw [show n - firstRow (j + 1) = (j + 1) * t by omega, Nat.mul_div_cancel_left _ (by omega)])
    · exact fun hu => absurd (mem_range.2 ((Nat.div_le_self _ _).trans_lt (by omega))) hu
  · exact sum_eq_zero fun t _ => if_neg fun he => h ⟨by omega, t, by omega⟩
