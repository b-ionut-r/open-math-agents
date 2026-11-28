import OMAStatements.S_oeis_a087324
import Mathlib
open OMA.S_oeis_a087324
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087324.main) := fun h => by
  obtain ⟨n, hn, hs⟩ := h.2 0 (by simp)
  have c (m) (h : sig m = 0) : m = 0 ∨ m = 1 :=
    Nat.primeFactors_eq_empty.1 (by simpa [sig] using congrArg Multiset.card h)
  obtain rfl : n = 1 := (c n hs).resolve_left (by have := hn.1; omega)
  have := c _ (hn.2.2.symm.trans hs)
  revert this
  decide
