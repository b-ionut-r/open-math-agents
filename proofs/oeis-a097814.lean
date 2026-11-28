import OMAStatements.S_oeis_a097814
import Mathlib

open OMA.S_oeis_a097814 in
theorem OMA.solution : type_of% @OMA.S_oeis_a097814.main := by
  rintro (_ | _ | m) h
  any_goals omega
  simp [a, Nat.factorial_succ, Finset.sum_range_succ]
  ring
