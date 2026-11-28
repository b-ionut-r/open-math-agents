import OMAStatements.S_oeis_a185020
import Mathlib

open OMA.S_oeis_a185020 in
theorem OMA.solution : type_of% @OMA.S_oeis_a185020.main := by
  have r (k : ℕ) : ((k : ℤ) + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
    have h := Nat.succ_mul_centralBinom_succ k
    rw [← succ_mul_catalan_eq_centralBinom (k + 1), ← succ_mul_catalan_eq_centralBinom k] at h
    have : (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * (2 * (2 * k + 1) * catalan k) := by
      nlinarith only [h]
    exact_mod_cast Nat.eq_of_mul_eq_mul_left k.succ_pos this
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, a]
  have s3 : s (m + 2 + 1) = 2 * s (m + 2) + 2 * s (m + 1) := rfl
  have r1 := r (m + 1)
  have r0 := r m
  push_cast at r1 r0 ⊢
  linear_combination ((m : ℤ) + 2) * s (m + 2 + 1) * r1 +
    ((m : ℤ) + 2) * (2 * (2 * ((m : ℤ) + 1) + 1)) * catalan (m + 1) * s3 +
    4 * (2 * (m : ℤ) + 3) * s (m + 1) * r0
