import OMAStatements.S_oeis_a151341
import Mathlib

open OMA.S_oeis_a151341 in
theorem OMA.solution : type_of% @OMA.S_oeis_a151341.main := by
  have r (k : ℕ) : ((k : ℚ) + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
    have h := Nat.succ_mul_centralBinom_succ k
    rw [← succ_mul_catalan_eq_centralBinom (k + 1), ← succ_mul_catalan_eq_centralBinom k] at h
    have : (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * (2 * (2 * k + 1) * catalan k) := by
      nlinarith only [h]
    exact_mod_cast Nat.eq_of_mul_eq_mul_left k.succ_pos this
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hM : ((k : ℚ) + 4) * motzkin (k + 2) = (2 * k + 5) * motzkin (k + 1) + 3 * (k + 1) * motzkin k := by
    simp only [motzkin]
    field_simp
  have hA := r (k + 1)
  have hB := r k
  simp only [Nat.reduceSubDiff, Nat.add_sub_cancel, a]
  push_cast at hA ⊢
  linear_combination ((k : ℚ) + 2) * (k + 3) * catalan (k + 2) * hM +
    (k + 2) * ((2 * k + 5) * motzkin (k + 1) + 3 * (k + 1) * motzkin k) * hA +
    6 * (k + 1) * (2 * k + 3) * motzkin k * hB
