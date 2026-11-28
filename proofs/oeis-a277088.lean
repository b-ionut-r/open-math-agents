import OMAStatements.S_oeis_a277088
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a277088.main) := fun h => by
  have := h.1 558 (by decide)
  revert this
  decide +kernel
