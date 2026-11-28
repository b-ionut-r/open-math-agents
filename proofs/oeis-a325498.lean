import OMAStatements.S_oeis_a325498
open OMA.S_oeis_a325498
theorem OMA.solution : type_of% @OMA.S_oeis_a325498.main := fun x y ⟨_, _, _, hz⟩ => ⟨by omega, by
  by_contra
  obtain ⟨d, h1, h2, h3, h4⟩ := (by decide : ∀ r < 6, ∃ d < 5, 1 ≤ d ∧ (r + d) % 2 ≠ 0 ∧ (r + d) % 3 ≠ 0)
    (x % 6) (Nat.mod_lt _ (by omega))
  exact hz (x + d) (by omega) (by omega) (by
    rw [Mem, selected, dif_pos (by omega)]; exact ⟨fun ⟨h, _⟩ => by omega, fun ⟨h, _⟩ => by omega⟩)⟩
