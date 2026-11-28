import OMAStatements.S_oeis_a131418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a131418.main := by
  intro n h
  have := Nat.modEq_nine_digits_sum n
  have := Nat.modEq_nine_digits_sum (n + (Nat.digits 10 n).sum)
  unfold OMA.S_oeis_a131418.IsTerm OMA.S_oeis_a131418.digitSum Nat.ModEq at *
  omega
