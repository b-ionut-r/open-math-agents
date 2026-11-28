import OMAStatements.S_oeis_a218621
open OMA.S_oeis_a218621 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a218621.main) := by
  intro H
  refine absurd ((H 81 9 (by norm_num) ⟨⟨by norm_num, 13, by norm_num [val]⟩, fun e ⟨he, _⟩ => ?_⟩).2.1
    ⟨by decide, by norm_num, by norm_num⟩).1.2.2 (by norm_num)
  have : e ∈ Nat.divisors 81 := by simp [he]
  rw [show Nat.divisors 81 = {1, 3, 9, 27, 81} by decide] at this
  simp at this
  rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [val]
