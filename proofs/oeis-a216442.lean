import OMAStatements.S_oeis_a216442
theorem OMA.solution : type_of% @OMA.S_oeis_a216442.main :=
  Set.infinite_of_injective_forall_mem (f := fun k => 5 + 5 ^ k)
    (fun _ _ h => Nat.pow_right_injective (by norm_num) (Nat.add_left_cancel h))
    fun k => ⟨1, 1, k, 2, 0, k, by simp, by simp, by simp⟩
