import OMAStatements.S_oeis_a129366
import Mathlib
open OMA.S_oeis_a129366
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a129366.main) := fun h => by
  have := h 6 le_rfl
  simp only [a, catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose, Finset.sum_range_succ] at this
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial] at this
