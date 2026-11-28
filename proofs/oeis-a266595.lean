import OMAStatements.S_oeis_a266595
import Mathlib

open OMA.S_oeis_a266595 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a266595.main) := fun h => by
  have := h.2.1 5 (by norm_num); revert this; decide +kernel
