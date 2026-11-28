import OMAStatements.S_oeis_a092634
import Mathlib

open OMA.S_oeis_a092634

lemma OMA.cl (n : ℕ) : a (n + 1) = 3 - ((n + 2).factorial : ℤ) := by
  induction n with
  | zero => decide
  | succ m ih =>
    simp only [a] at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega)]
    simp [Nat.factorial_succ] at ih ⊢
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a092634.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 + 1 := ⟨n - 5, by omega⟩
  rw [show m + 4 + 1 - 1 = m + 3 + 1 by omega, show m + 4 + 1 - 2 = m + 2 + 1 by omega,
    show m + 4 + 1 - 3 = m + 1 + 1 by omega, OMA.cl, OMA.cl, OMA.cl, OMA.cl]
  simp [Nat.factorial_succ]
  ring
