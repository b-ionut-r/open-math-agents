import OMAStatements.S_oeis_a273798
import Mathlib

open OMA.S_oeis_a273798 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273798.main := by
  rintro x ⟨m, p, hp, hpm, rfl⟩
  have hx : 0 < 2 ^ m * p := by have := hp.pos; positivity
  have h := (Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').1 (dvd_mul_right _ _)
  have h1 : oddPart (2 ^ m * p) ≤ p :=
    (Nat.div_le_div_left (Nat.pow_le_pow_right two_pos h) (by positivity)).trans (by simp)
  exact ⟨hx, by nlinarith [Nat.pow_le_pow_left h1 2]⟩
