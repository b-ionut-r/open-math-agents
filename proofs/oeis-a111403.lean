import OMAStatements.S_oeis_a111403
import Mathlib
open OMA.S_oeis_a111403
theorem OMA.solution : type_of% @OMA.S_oeis_a111403.main := by
  have e (k : ℕ) : A002716 (2 * k + 1 + 1) = A002716 (2 * k + 1) ^ 2 - 3 * A002716 (2 * k + 1) + 3 := by
    rw [A002716, if_pos (by omega)]
  have o (n : ℕ) : A002716 (2 * n + 1) = 2 ^ 2 ^ (n + 1) + 1 := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, A002716, if_neg (by omega), e, ih,
        pow_succ (2 : ℕ) (k + 1), pow_mul]
      ring
  rintro (_ | k)
  · rfl
  · simp only [a, f]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, e, o, pow_succ (2 : ℕ) (k + 1), pow_mul]
    push_cast
    ring
