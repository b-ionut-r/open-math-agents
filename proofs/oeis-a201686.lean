import OMAStatements.S_oeis_a201686
import Mathlib

open OMA.S_oeis_a201686 in
theorem OMA.solution : type_of% @OMA.S_oeis_a201686.main := by
  have h (k : ℕ) : ((k : ℤ) + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have o (k : ℕ) : 2 * ((2 * k + 1).choose k : ℤ) = (k + 1).centralBinom := by
    rw [Nat.centralBinom, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.choose_succ_succ,
      Nat.choose_symm_half]
    push_cast
    ring
  have E (j : ℕ) : (2 * j).choose (2 * j / 2) = j.centralBinom := by
    rw [Nat.mul_div_cancel_left _ two_pos]; rfl
  have O (j : ℕ) : (2 * j + 1).choose ((2 * j + 1) / 2) = (2 * j + 1).choose j := by
    rw [show (2 * j + 1) / 2 = j by omega]
  intro n hn
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n <;> obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  · simp only [show 2 * (i + 2) - 1 = 2 * (i + 1) + 1 by omega, show 2 * (i + 2) - 2 = 2 * (i + 1) by omega,
      show 2 * (i + 2) - 3 = 2 * i + 1 by omega, show 2 * (i + 2) - 4 = 2 * i by omega, a, E, O]
    have p1 := o (i + 1)
    have p0 := o i
    have q0 := h i
    push_cast at p1 p0 q0 ⊢
    linear_combination -(2 * (i : ℤ) + 5) * p1 + (8 * (i : ℤ) + 7) * p0 + 2 * q0
  · simp only [show 2 * (i + 2) + 1 - 1 = 2 * (i + 2) by omega,
      show 2 * (i + 2) + 1 - 2 = 2 * (i + 1) + 1 by omega, show 2 * (i + 2) + 1 - 3 = 2 * (i + 1) by omega,
      show 2 * (i + 2) + 1 - 4 = 2 * i + 1 by omega, a, E, O]
    have p2 := o (i + 2)
    have p1 := o (i + 1)
    have p0 := o i
    have q2 := h (i + 2)
    have q1 := h (i + 1)
    push_cast at p2 p1 p0 q2 q1 ⊢
    linear_combination ((i : ℤ) + 3) * p2 - (3 * (i : ℤ) + 4) * p1 - 4 * ((i : ℤ) + 1) * p0 + q2 - 3 * q1
