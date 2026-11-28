import OMAStatements.S_oeis_a383456
import Mathlib
open OMA.S_oeis_a383456
theorem OMA.solution : type_of% @OMA.S_oeis_a383456.main := fun n => by
  show hyperCoeff (n + 1) 1 - hyperCoeff (n + 1 + 1) 0 = _
  simp only [hyperCoeff, Nat.cast_choose ℚ (by omega : n ≤ 2 * n + 4), show 2 * n + 4 - n = n + 3 + 1 by omega,
    show 2 * (n + 1) + 3 * 1 = 2 * n + 4 + 1 by ring, show 1 + (n + 1) + 2 * 1 = n + 3 + 1 by ring,
    show 2 * (n + 1 + 1) + 3 * 0 = 2 * n + 4 by ring, show 1 + (n + 1 + 1) + 2 * 0 = n + 3 by ring, Nat.factorial_succ]
  push_cast
  field_simp
  ring
