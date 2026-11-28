import OMAStatements.S_oeis_a347684
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347684.main) := fun H => by
  have := H 1 1 1 le_rfl le_rfl le_rfl
  revert this
  decide +kernel
