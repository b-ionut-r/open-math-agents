import OMAStatements.S_oeis_a121285
import Mathlib

open OMA.S_oeis_a121285 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121285.main := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℚ, ∀ i, c i = (i.choose (i / 2) : ℚ) := ⟨_, fun _ => rfl⟩
  have h (k : ℕ) : ((k : ℚ) + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have o (k : ℕ) : 2 * ((2 * k + 1).choose k : ℚ) = (k + 1).centralBinom := by
    rw [Nat.centralBinom, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.choose_succ_succ,
      Nat.choose_symm_half]
    push_cast
    ring
  have E (j : ℕ) : c (2 * j) = j.centralBinom := by rw [hc, Nat.mul_div_cancel_left _ two_pos]; rfl
  have O (j : ℕ) : c (2 * j + 1) = (2 * j + 1).choose j := by rw [hc, show (2 * j + 1) / 2 = j by omega]
  have hR (i : ℕ) : ((i : ℚ) + 3) * c (i + 2) = 2 * c (i + 1) + 4 * ((i : ℚ) + 1) * c i := by
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [show 2 * t + 2 = 2 * (t + 1) by ring]
      simp only [E, O]
      push_cast
      linear_combination -o t + 2 * h t
    · rw [show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by ring, show 2 * t + 1 + 1 = 2 * (t + 1) by ring]
      simp only [E, O]
      have p1 := o (t + 1)
      have q1 := h (t + 1)
      push_cast at p1 q1 ⊢
      linear_combination ((t : ℚ) + 2) * p1 - 4 * ((t : ℚ) + 1) * o t + q1
  have ha (k : ℕ) : a (k + 2)
      = ((k : ℚ) + 5) * 2 ^ (k + 2) / 4 - ((k : ℚ) + 2) * c (k + 1) - ((k : ℚ) + 1) * c k := by
    rw [a, if_neg (by omega), show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, hc, hc]
    push_cast
    ring
  intro n hn
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> norm_num [a]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  simp only [Nat.reduceSubDiff, ha]
  have H2 := hR (m + 2)
  have H1 := hR (m + 1)
  have H0 := hR m
  push_cast at H2 H1 ⊢
  linear_combination ((m : ℚ) + 4) * (3 * ((m : ℚ) + 5) ^ 2 - 27 * ((m : ℚ) + 5) + 56) * H2
    + (((m : ℚ) + 6) * (3 * ((m : ℚ) + 5) ^ 2 - 27 * ((m : ℚ) + 5) + 56)
        - 2 * (m : ℚ) * (3 * ((m : ℚ) + 5) ^ 2 - 12 * ((m : ℚ) + 5) + 5)) * H1
    - 2 * ((m : ℚ) + 2) * (3 * ((m : ℚ) + 5) ^ 2 - 21 * ((m : ℚ) + 5) + 32) * H0
