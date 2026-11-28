import OMAStatements.S_oeis_a302689
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a302689.main) := fun H => by
  have := H 6 (by norm_num)
  revert this
  decide +kernel
