import OMAStatements.S_oeis_a282655
import Mathlib

open OMA.S_oeis_a282655 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282655.main) := fun h => by
  have := h.1 7 (by norm_num); revert this; decide +kernel
