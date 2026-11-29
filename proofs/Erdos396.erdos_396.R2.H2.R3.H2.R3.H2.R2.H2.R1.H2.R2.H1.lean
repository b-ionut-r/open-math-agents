import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R2
import Mathlib

open Finset

namespace OMAA6deDigitCarry

theorem main : ∀ p n : ℕ, p.Prime → (∃ r : ℕ, p ≤ 2 * (n / p ^ r % p)) →
    ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) := by
  intro p n _ ⟨r, hr⟩
  refine ⟨r + 1, by omega, ?_⟩
  rw [Nat.mod_pow_succ, pow_succ]
  calc p ^ r * p = p * p ^ r := by ring
    _ ≤ 2 * (n / p ^ r % p) * p ^ r := Nat.mul_le_mul_right _ hr
    _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
    _ ≤ 2 * (n % p ^ r + p ^ r * (n / p ^ r % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

end OMAA6deDigitCarry

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R2.H1 := OMAA6deDigitCarry.main
