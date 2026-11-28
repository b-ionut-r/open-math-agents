import OMAStatements.S_oeis_a131016
open OMA.S_oeis_a131016
theorem OMA.solution : type_of% @OMA.S_oeis_a131016.main := fun s hs => by
  have f {m} (h : IsSemiprime m) : 4 ≤ m := by
    obtain ⟨p, q, hp, hq, rfl⟩ := h; exact Nat.mul_le_mul hp.two_le hq.two_le
  have := f hs
  have hm : s ∈ {m | IsSemiprime m ∧ m ≡ 1 [MOD s - 1]} :=
    ⟨hs, ((Nat.modEq_iff_dvd' (by omega)).2 dvd_rfl).symm⟩
  have ha : a (s - 1) ∈ _ := Nat.sInf_mem ⟨s, hm⟩
  refine ⟨s - 1, by omega, le_antisymm (Nat.sInf_le hm) ?_⟩
  by_contra! h
  have := f ha.1
  have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' (by omega)).1 ha.2.symm)
  omega
