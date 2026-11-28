import OMAStatements.S_oeis_a239351
import Mathlib.Tactic
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a239351.main) := fun h => by
  have := h (-472715493453327032) (-569936821113563493509) 569936821221962380720 ⟨by norm_num, by norm_num, by norm_num⟩
  omega
