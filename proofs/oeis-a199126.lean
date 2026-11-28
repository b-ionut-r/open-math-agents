import OMAStatements.S_oeis_a199126
open OMA.S_oeis_a199126
theorem OMA.solution : type_of% @OMA.S_oeis_a199126.main := fun n _ => by
  unfold a A190917
  congr 1
  refine Finset.filter_congr fun w _ => ?_
  have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ) (f := w)
    fun x _ => Finset.mem_coe.2 (Finset.mem_univ (w x))
  rw [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin] at this
  change 3 * n = numOcc w 0 + numOcc w 1 + numOcc w 2 at this
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun v => ?_, h1, h3⟩
    have := h2 0 1; have := h2 1 0; have := h2 0 2; have := h2 2 0; have := h2 1 2; have := h2 2 1
    rcases (by decide : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2) v with rfl | rfl | rfl <;> omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, fun u v => by have := h1 u; have := h1 v; omega, h3⟩
