import OMAStatements.S_oeis_a034699
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a034699.main) := fun h => by
  have := h 4177 4201 (by norm_num) (by norm_num) (by decide) (fun r a b => by interval_cases r <;> norm_num)
    4180 4199 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  omega
