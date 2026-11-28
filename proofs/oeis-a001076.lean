import OMAStatements.S_oeis_a001076
import Mathlib
open OMA.S_oeis_a001076
theorem OMA.solution : type_of% @OMA.S_oeis_a001076.main := by
  have k (n) : (2 : ℤ) * A001076 (n + 1) = A001076 (n + 2) - A001077 (n + 1) ∧
      (2 : ℤ) * A001076 (n + 2) = A001076 (n + 3) - A001077 (n + 2) := by
    induction n with
    | zero => decide
    | succ n ih => refine ⟨ih.2, ?_⟩; simp only [A001076, A001077] at *; push_cast at *; linear_combination 4 * ih.2 + ih.1
  exact fun n => (k n).1
