import OMAStatements.S_oeis_a192023
open OMA.S_oeis_a192023 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a192023.main) := by
  intro H
  have := H 3 (by norm_num)
  have h : (comb 1).dist (0, 0) (0, 1) = 1 := SimpleGraph.dist_eq_one_iff_adj.2 (by simp [comb])
  rw [show count 3 = 2 by decide] at this
  simp [wiener, Fintype.sum_prod_type, h, SimpleGraph.dist_comm.trans h] at this
