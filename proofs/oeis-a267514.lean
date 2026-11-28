import OMAStatements.S_oeis_a267514

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267514.main) :=
  fun h => absurd (h.1 62 (by norm_num)) (by decide +kernel)
