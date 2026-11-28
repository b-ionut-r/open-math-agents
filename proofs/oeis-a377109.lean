import OMAStatements.S_oeis_a377109
open OMA.S_oeis_a377109 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377109.main) := by
  intro h
  obtain ⟨k, hk, H, -, hw⟩ := h 2 Nat.prime_two
  obtain ⟨⟨c, hc⟩, -⟩ := hw [4] (by simp [displayed])
  obtain ⟨i, hi⟩ := (H 1).1 (by decide)
  have h0 := (H (k 0)).2 ⟨0, rfl⟩
  have h1 := (H (k 1)).2 ⟨1, rfl⟩
  have := hk.monotone (Nat.zero_le i)
  have := hk.lt_iff_lt.2 one_pos
  obtain e | e : k 0 = 0 ∨ k 0 = 1 := by omega
  · rw [e] at h0; revert h0; decide
  obtain ⟨_ | j, hj⟩ := (H 3).1 (by decide)
  · omega
  have := hk.monotone (show 1 ≤ j + 1 by omega)
  obtain f | f : k 1 = 2 ∨ k 1 = 3 := by omega
  · rw [f] at h1; revert h1; decide
  · have := hc 0; simp [gap, e, f, Nat.mod_one] at this
