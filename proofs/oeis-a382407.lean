import OMAStatements.S_oeis_a382407

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a382407.main) := by
  intro H
  rcases (H 10 (by norm_num)).mp (by decide +kernel) with h | ⟨_ | j, h⟩ | ⟨_ | j, h⟩ <;>
    simp [pow_succ] at h <;> omega
