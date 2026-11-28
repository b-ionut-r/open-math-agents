import OMAStatements.S_oeis_a377110
open OMA.S_oeis_a377110 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377110.main) := by
  intro h
  obtain ⟨k, hk, H, -, hw⟩ := h 2 Nat.prime_two
  obtain ⟨⟨c, hc⟩, -⟩ := hw [4] (by simp [displayed])
  obtain ⟨i, hi⟩ := (H 0).1 (by decide)
  obtain ⟨_ | j, hj⟩ := (H 2).1 (by decide)
  all_goals have := hk.monotone (Nat.zero_le i); have := hk.lt_iff_lt.2 one_pos
  · omega
  have := hk.monotone (show 1 ≤ j + 1 by omega)
  have h1 := (H (k 1)).2 ⟨1, rfl⟩
  obtain e | e : k 1 = 1 ∨ k 1 = 2 := by omega
  · rw [e] at h1; revert h1; decide
  · have := hc 0; simp [gap, e, Nat.mod_one] at this; omega
