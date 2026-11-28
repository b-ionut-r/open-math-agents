import OMAStatements.S_oeis_a121636
import Mathlib

open OMA.S_oeis_a121636 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121636.main := fun n hn => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  show a (m + 2 + 3) + _ * a (m + 1 + 3) + _ * a (m + 3) + _ * a (m + 2) = 0
  simp only [a, Nat.factorial_succ]
  push_cast
  ring
