import OMAStatements.S_oeis_a126726
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a126726.main) :=
  fun h => absurd (h 2 (by norm_num)) (by decide +kernel)
