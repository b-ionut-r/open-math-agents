import OMAStatements.S_oeis_a382074
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a382074.main) := fun h => absurd h.2.1 (by decide +kernel)
