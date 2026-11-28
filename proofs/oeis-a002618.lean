import OMAStatements.S_oeis_a002618
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002618.main) := fun h => by
  have := h 4 (by norm_num)
  simp only [show ∀ f : Fin 4 → Fin 4, OMA.S_oeis_a002618.IsAPPermutation f from
    fun f => ⟨0, 0, fun h => absurd h (by decide)⟩, and_true, Nat.card_eq_fintype_card] at this
  revert this
  decide +kernel
