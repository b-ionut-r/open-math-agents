import OMAStatements.S_oeis_a051397
import Mathlib

open OMA.S_oeis_a051397 in
theorem OMA.solution : type_of% @OMA.S_oeis_a051397.main := by
  rintro (_ | _ | m) h
  any_goals omega
  simp [a, Nat.factorial_succ, Finset.sum_range_succ]
  ring
