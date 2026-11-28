import OMAStatements.S_oeis_a005251
import Mathlib

open OMA.S_oeis_a005251

theorem OMA.solution : type_of% @OMA.S_oeis_a005251.main := by
  have key (n : ℕ) :
      (a (n + 1) + (-1) ^ n * b n = 2 * c (n + 1) ∧
        a (n + 2) + (-1) ^ (n + 1) * b (n + 1) = 2 * c (n + 2) ∧
        a (n + 3) + (-1) ^ (n + 2) * b (n + 2) = 2 * c (n + 3)) ∧
      1 ≤ (-1) ^ n * b n ∧ (-1) ^ n * b n ≤ (-1) ^ (n + 1) * b (n + 1) ∧
        (-1) ^ (n + 1) * b (n + 1) ≤ (-1) ^ (n + 2) * b (n + 2) := by
    induction n with
    | zero => decide
    | succ m ih =>
      simp only [pow_succ, a, b, c, show m + 1 + 3 = m + 3 + 1 by rfl] at *
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
  intro n
  obtain ⟨⟨h, -⟩, g, -⟩ := key n
  rcases neg_one_pow_eq_or ℤ n with e | e <;> rw [e] at g h
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [abs_of_neg (by linarith)]; linarith
