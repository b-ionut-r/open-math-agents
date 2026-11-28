import OMAStatements.S_oeis_a121580
import Mathlib
open OMA.S_oeis_a121580
theorem OMA.solution : type_of% @OMA.S_oeis_a121580.main := fun n hn => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  simp only [show m + 5 - 1 = m + 2 + 2 from rfl, show m + 5 - 2 = m + 1 + 2 from rfl, show m + 5 - 3 = m + 2 from rfl,
    show m + 5 - 4 = m + 1 from rfl, show m + 5 = m + 3 + 2 from rfl, a, Nat.factorial_succ]
  push_cast
  ring
