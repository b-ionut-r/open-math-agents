import OMAReductions.R_oeis_a266230_R1
theorem OMA.solution : OMA.R_oeis_a266230_R1.H1 := by
  rintro m (rfl | ⟨h, g⟩ | ⟨h, g⟩)
  · exact ⟨3, 1, 2, by norm_num⟩
  all_goals first
    | obtain ⟨t, rfl⟩ : ∃ t, m = 47 - 42 * t := ⟨(47 - m) / 42, by omega⟩
      exact ⟨t ^ 3 + 6 * t + 4, 2 * t - 1, t ^ 2 + 4, by nlinarith [pow_pos (by omega : 0 < t) 3], by omega, by positivity, by ring⟩
    | obtain ⟨s, rfl⟩ : ∃ s, m = 54 * s + 27 := ⟨(m - 27) / 54, by omega⟩
      exact ⟨s ^ 3 + 6 * s ^ 2 + 6 * s, 2 * s + 3, s ^ 2 + 4 * s, by nlinarith [pow_pos (by omega : 0 < s) 3], by omega, by nlinarith, by ring⟩
