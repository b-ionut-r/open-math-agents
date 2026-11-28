import OMAStatements.S_mo_295663

theorem OMA.solution : type_of% @OMA.S_mo_295663.main := fun n C R => ⟨fun ⟨M, hC, hR⟩ => by
  simp only [← hC, ← hR]; exact Finset.sum_comm, fun h => by
  cases n with
  | zero => exact ⟨0, fun j => j.elim0, fun i => i.elim0⟩
  | succ k =>
    refine ⟨fun i j => (if i = 0 then C j else 0) + if j = 0 then R i - if i = 0 then ∑ k, R k else 0
      else 0, fun j => ?_, fun i => ?_⟩ <;>
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, h]⟩
