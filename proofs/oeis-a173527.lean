import OMAStatements.S_oeis_a173527
open OMA.S_oeis_a173527
theorem OMA.solution : type_of% @OMA.S_oeis_a173527.main := by
  refine ⟨by simp [a], fun N => ?_⟩
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, ih, show 7 * (N + 1) = 7 * N + 7 by ring,
      List.range_add, List.map_append]
    congr 1
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, phi, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 hi
    simp only [a, Nat.add_sub_cancel, Function.comp_apply]
    rcases Nat.eq_zero_or_pos (7 * N + i) with h | h
    · obtain ⟨rfl, rfl⟩ : N = 0 ∧ i = 0 := by omega
      rfl
    rw [Nat.digits_def' (by norm_num) h, List.sum_cons, show (7 * N + i) % 7 = i by omega,
      show (7 * N + i) / 7 = N by omega]
    ring
