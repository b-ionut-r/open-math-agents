import OMAStatements.S_oeis_a159619
open OMA.S_oeis_a159619 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a159619.main) := by
  intro H
  have e : ∀ n v, a026491 n < v → a001285 (v - 1) = a001285 n →
      (∀ m < v, a026491 n < m → a001285 (m - 1) ≠ a001285 n) → a026491 (n + 1) = v :=
    fun n v h1 h2 h3 => le_antisymm (Nat.sInf_le ⟨h1, h2⟩)
      (le_csInf ⟨v, h1, h2⟩ fun m ⟨a, b⟩ => not_lt.1 fun hm => h3 m hm a b)
  have h1 := e 0 4 (by decide) (by decide) (by decide)
  have h2 := e 1 5 (by rw [h1]; decide) (by decide) (by rw [h1]; decide)
  have h3 := e 2 8 (by rw [h2]; decide) (by decide) (by rw [h2]; decide)
  have := H 1 le_rfl
  norm_num [h3, show a 1 = 4 from rfl] at this
