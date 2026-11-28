import OMAStatements.S_oeis_a325499
open OMA.S_oeis_a325499

theorem OMA.solution : type_of% @OMA.S_oeis_a325499.main := by
  have e (n : ℕ) : selected n ↔ 0 < n ∧ ¬ (2 ∣ n ∧ selected (n / 2)) ∧ ¬ (3 ∣ n ∧ selected (n / 3)) := by
    rw [selected]; by_cases h : 0 < n <;> simp [h]
  have s (n : ℕ) (h : n % 2 ≠ 0 ∧ n % 3 ≠ 0 ∧ 0 < n) : selected n :=
    (e n).2 ⟨h.2.2, fun _ => by omega, fun _ => by omega⟩
  rintro x y ⟨hxy, -, -, hz⟩
  refine ⟨by omega, ?_⟩
  by_contra
  obtain ⟨d, h, h', hC⟩ := (by decide : ∀ r < 36, ∃ d < 8, 1 ≤ d ∧
    ((r + d) % 4 = 2 ∧ (r + d) % 3 ≠ 0 ∨ (r + d) % 6 = 3 ∧ (r + d) % 9 ≠ 0)) (x % 36) (by omega)
  refine hz (x + d) (by omega) (by omega) ⟨by omega, fun h => ?_⟩
  rw [e] at h
  rcases hC with hC | hC
  · exact h.2.1 ⟨by omega, s _ ⟨by omega, by omega, by omega⟩⟩
  · exact h.2.2 ⟨by omega, s _ ⟨by omega, by omega, by omega⟩⟩
