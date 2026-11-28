import OMAStatements.S_oeis_a377115

open OMA.S_oeis_a377115 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377115.main) := by
  intro h
  obtain ⟨phase, hph⟩ := ((h 7 (by norm_num)).2 [14, 4, 4, 2, 12, 1, 11, 5, 1, 18] (by simp [displayed])).1
  have h0 := hph 0
  have e0 := Nat.nth_count (p := fun n => 7 ∣ a n) (n := 0) (by decide)
  have e1 := Nat.nth_count (p := fun n => 7 ∣ a n) (n := 8) (by decide +kernel)
  rw [Nat.count_zero] at e0
  rw [show Nat.count (fun n => 7 ∣ a n) 8 = 1 by decide +kernel] at e1
  simp only [gap, e0, e1, List.length_cons] at h0
  have := Nat.mod_lt (0 + phase) (show 10 > 0 by norm_num)
  generalize (0 + phase) % 10 = r at h0 this
  interval_cases r <;> simp at h0
