import OMAStatements.S_oeis_a210376
open OMA.S_oeis_a210376 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a210376.main) := by
  rintro ⟨-, c, r⟩
  have h : a 2 = 10 := by unfold a; decide
  have h0 := r 6 (by norm_num)
  have h3 := c 3 (by norm_num)
  have h4 := c 4 (by norm_num)
  have h5 := c 5 (by norm_num)
  have h6 := c 6 (by norm_num)
  norm_num [h] at h0 h3 h4 h5 h6
  linarith
