import OMAStatements.S_oeis_a309878
open OMA.S_oeis_a309878 Complex

theorem OMA.solution : type_of% @OMA.S_oeis_a309878.main := by
  have c (n : ℕ) : b n = -2 * I * (1 + I) ^ n + (I - 1) * n + 2 * I := by
    induction n with
    | zero => simp [b]
    | succ n ih => rw [b, ih]; push_cast; linear_combination ((n : ℂ) + 2) * I_sq
  refine ⟨fun n hn => ?_, fun n => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have h : b (m + 4) = 4 * b (m + 3) - 7 * b (m + 2) + 6 * b (m + 1) - 2 * b m := by
      simp only [c]
      push_cast
      have hw : (1 + I) ^ 2 - 2 * (1 + I) + 2 = 0 := by linear_combination I_sq
      generalize 1 + I = w at hw ⊢
      linear_combination -2 * I * w ^ m * (w - 1) ^ 2 * hw
    simp [a, show m + 4 - 1 = m + 3 from rfl, show m + 4 - 2 = m + 2 from rfl, show m + 4 - 3 = m + 1 from rfl, h]
  · rw [a, c, show (1 - I) ^ n = (starRingEnd ℂ) ((1 + I) ^ n) by simp [sub_eq_add_neg]]
    generalize (1 + I) ^ n = z
    apply Complex.ext <;> simp; ring
