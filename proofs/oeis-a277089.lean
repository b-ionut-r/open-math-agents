import OMAStatements.S_oeis_a277089
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a277089.main) := fun h => by
  have := h.1 44 (by decide)
  revert this
  decide +kernel
