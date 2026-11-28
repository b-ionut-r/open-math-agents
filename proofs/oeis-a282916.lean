import OMAStatements.S_oeis_a282916
import Mathlib

open OMA.S_oeis_a282916 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282916.main) := fun h => by
  have := h.1 10 (by norm_num); revert this; decide +kernel
