import OMAStatements.S_oeis_a001566
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001566.main) :=
  fun h => h.1 1 (by decide) 2 (by decide) (by decide +kernel)
