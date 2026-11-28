import OMAStatements.S_oeis_a267186
import Mathlib

open OMA.S_oeis_a267186 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267186.main) := fun h => by
  have := h.1 6 (by norm_num); revert this; decide +kernel
