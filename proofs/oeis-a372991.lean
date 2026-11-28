import OMAStatements.S_oeis_a372991
import Mathlib

open OMA.S_oeis_a372991 in
theorem OMA.solution : type_of% @OMA.S_oeis_a372991.main := by
  have pos (n : ℕ) : 0 < a n ∧ 0 < a (n + 1) := by
    induction n with
    | zero => simp [a]
    | succ k ih => exact ⟨ih.2, by rw [a]; exact div_pos (by positivity) (mul_pos ih.2 ih.1)⟩
  rintro (_ | _ | _ | m) hn
  iterate 3 omega
  have h0 := (pos m).1.ne'
  have h1 := (pos m).2.ne'
  simp only [a, show 2 * (m + 1 + 2) = 2 * (m + 2) + 1 + 1 by ring, Nat.factorial_succ]
  field_simp
  push_cast
  ring
