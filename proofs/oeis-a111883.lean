import OMAStatements.S_oeis_a111883
import Mathlib

open OMA.S_oeis_a111883 in
theorem OMA.solution : type_of% @OMA.S_oeis_a111883.main := by
  rintro (_ | _ | _ | m) h
  any_goals omega
  simp [a, involutions]
  ring
