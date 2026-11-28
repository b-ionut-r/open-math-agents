import OMAStatements.S_oeis_a357127
import Mathlib

open OMA.S_oeis_a357127 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357127.main) := fun h => by
  have := h.2 16 18 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel); revert this; decide +kernel
