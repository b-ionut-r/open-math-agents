import OMAStatements.S_oeis_a071069
open OMA.S_oeis_a071069
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a071069.main) := fun h => by
  have := (h 23 (by norm_num)).1
  have : a 23 ≤ 63 := by
    rw [a, dif_pos (by norm_num)]
    exact (Finset.min'_le _ _ (Finset.mem_image_of_mem a070923
      (Finset.mem_Ioo.2 ⟨by norm_num, by norm_num⟩ : 13537 ∈ _))).trans (Finset.min'_le _ _
      (Finset.mem_image.2 ⟨568, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by norm_num), by norm_num⟩, by norm_num⟩))
  have : (a 23 : ℚ) ≤ 63 := by exact_mod_cast this
  linarith
