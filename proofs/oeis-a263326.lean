import OMAStatements.S_oeis_a263326
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263326.main) := fun h => by
  have := (h 31 1 (by norm_num) (by norm_num)).1 (show 5 ∈ Set.Ioi 0 by norm_num) (show 1829 ∈ Set.Ioi 0 by norm_num) (by
    simp only [OMA.S_oeis_a263326.shiftedDivisorSum, show Nat.divisors 5 = {1, 5} by decide,
      show Nat.divisors 1829 = {1, 31, 59, 1829} by decide +kernel]
    norm_num)
  norm_num at this
