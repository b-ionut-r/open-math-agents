import OMAStatements.S_oeis_a026005
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Cast

theorem OMA.solution : type_of% @OMA.S_oeis_a026005.main := by
  intro k
  rw [OMA.S_oeis_a026005.a, OMA.S_oeis_a026005.a, OMA.S_oeis_a026005.a, Nat.cast_choose ℚ (show k + 2 ≤ 4 * (k + 2) + 1 by omega),
    Nat.cast_choose ℚ (show k + 1 ≤ 4 * (k + 1) + 1 by omega), Nat.cast_choose ℚ (show k ≤ 4 * k + 1 by omega),
    show 4 * (k + 2) + 1 - (k + 2) = 3 * k + 1 + 6 by omega, show 4 * (k + 1) + 1 - (k + 1) = 3 * k + 1 + 3 by omega,
    show 4 * k + 1 - k = 3 * k + 1 by omega]
  simp only [show 4 * (k + 2) + 1 = 4 * k + 1 + 8 by omega,
    show 4 * (k + 1) + 1 = 4 * k + 1 + 4 by omega, Nat.factorial_succ]
  push_cast
  field_simp
  ring
