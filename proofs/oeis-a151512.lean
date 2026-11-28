import OMAStatements.S_oeis_a151512
open OMA.S_oeis_a151512
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a151512.main) := fun h => by
  have h1 := h.1 8 7 (by norm_num) (by norm_num)
  have : 0 < eqRel 7 1 := Finset.card_pos.2 ⟨Finpartition.indiscrete Finset.univ_nonempty.ne_empty,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.card_singleton _⟩⟩
  simp only [Nat.reduceSub] at h1
  rw [← h1, A151512, A151359] at this
  obtain ⟨P, hP⟩ := Finset.card_pos.1 this
  obtain ⟨-, hc, h6⟩ := Finset.mem_filter.1 hP
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hc
  have := P.sup_parts
  rw [hb, Finset.sup_singleton] at this
  have := (h6 b (hb ▸ Finset.mem_singleton_self b)).2
  simp_all
