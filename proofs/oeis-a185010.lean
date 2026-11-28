import OMAStatements.S_oeis_a185010
import Mathlib

open OMA.S_oeis_a185010 in
theorem OMA.solution : type_of% @OMA.S_oeis_a185010.main := by
  have r (k : ℕ) : ((k : ℤ) + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
    have h := Nat.succ_mul_centralBinom_succ k
    rw [← succ_mul_catalan_eq_centralBinom (k + 1), ← succ_mul_catalan_eq_centralBinom k] at h
    have : (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * (2 * (2 * k + 1) * catalan k) := by
      nlinarith only [h]
    exact_mod_cast Nat.eq_of_mul_eq_mul_left k.succ_pos this
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, a]
  have hb : (b (k + 3) : ℤ) = 2 * b (k + 2) + 3 * b (k + 1) := by
    exact_mod_cast (rfl : b (k + 3) = 2 * b (k + 2) + 3 * b (k + 1))
  have c1 := r (k + 1)
  have c0 := r k
  push_cast at c1 c0 ⊢
  linear_combination ((k : ℤ) + 2) * b (k + 3) * c1 +
    2 * ((k : ℤ) + 2) * (2 * (k : ℤ) + 3) * catalan (k + 1) * hb + 6 * (2 * (k : ℤ) + 3) * b (k + 1) * c0
