import OMAStatements.S_oeis_a293452

open OMA.S_oeis_a293452

/-- At width two the only nonsink fires once, sending both horizontal grains to the sink. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a293452.main) := by
  intro h
  have hrun : completes (initial 2) [1] := by
    change (1 : Fin 2).val ≠ 0 ∧ 4 ≤ initial 2 1 ∧ ∀ j, topple (initial 2) 1 j < 4
    decide
  have hformula := (h 2 (by decide) 1).mp ⟨[1], hrun, rfl⟩
  exact (by decide : 1 ≠ rectangleSum 2) hformula
