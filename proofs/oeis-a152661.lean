import OMAStatements.S_oeis_a152661
import Mathlib

open OMA.S_oeis_a152661 in
theorem OMA.solution : type_of% @OMA.S_oeis_a152661.main := by
  refine ⟨fun t => ?_, fun t => ?_⟩ <;> obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' t <;>
    simp only [sameParity, evenOddPairs, Nat.add_assoc, Nat.reduceAdd, Nat.add_sub_cancel,
      show ∀ c, (2 * j + c) / 2 = j + c / 2 by omega, show ∀ c, 2 * j + (c + 1) - 1 = 2 * j + c by omega,
      show ∀ c, 2 * j + (c + 2) - 2 = 2 * j + c by omega, Nat.reduceDiv, Nat.factorial_succ] <;>
    push_cast <;> ring
