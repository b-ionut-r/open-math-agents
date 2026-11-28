import OMAStatements.S_oeis_a267877
import Mathlib

open OMA.S_oeis_a267877 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267877.main) := fun h => by
  have := h.1 5 (by norm_num); revert this; decide +kernel
