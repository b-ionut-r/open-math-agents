import OMAStatements.S_oeis_a067281
open OMA.S_oeis_a067281 Multiset

theorem OMA.solution : type_of% @OMA.S_oeis_a067281.main := fun n => by
  have h : 2 * n + 1 ∉ classes (2 * n) := by
    simp only [classes, mem_coe, List.mem_map, List.mem_range]
    rintro ⟨k, hk, he⟩
    have := Nat.ordCompl_le (k + 1) 2
    omega
  have e : classes (2 * n + 1) = (2 * n + 1) ::ₘ classes (2 * n) := by
    rw [classes, classes, List.range_succ, List.map_append, ← coe_add, add_comm]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 2 * n + 1 by omega)]
  rw [a, a, e, countPerms_filter_ne (2 * n + 1), count_cons_self, count_eq_zero_of_notMem h,
    filter_cons_of_neg _ (by simp), filter_eq_self.2 fun _ hy => (ne_of_mem_of_not_mem hy h).symm]
  simp [classes]
