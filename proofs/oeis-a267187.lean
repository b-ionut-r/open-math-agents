import OMAStatements.S_oeis_a267187
import Mathlib

open OMA.S_oeis_a267187 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267187.main) := fun h => by
  have := h.1 8 (by norm_num); revert this; decide +kernel
