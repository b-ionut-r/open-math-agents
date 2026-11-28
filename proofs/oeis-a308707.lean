import OMAStatements.S_oeis_a308707
open OMA.S_oeis_a308707 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308707.main) := by
  intro H
  have := H.2 14 (by norm_num)
  simp [a, ArithmeticFunction.sigma_one_apply] at this
  revert this
  decide
