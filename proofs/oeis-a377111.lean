import OMAStatements.S_oeis_a377111
open OMA.S_oeis_a377111 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377111.main) := by
  intro h
  obtain ⟨k, hk, H, -, hw⟩ := h 2 Nat.prime_two
  obtain ⟨⟨c, hc⟩, -⟩ := hw [3, 3, 1, 2, 2, 1] (by simp [displayed])
  have D : ∀ m < 7, (2 ∣ a m ↔ m % 2 = 0) := by decide
  have s : ∀ j < 3, k j = 2 * j → k (j + 1) = 2 * j + 2 := by
    intro j hj e
    obtain ⟨i, hi⟩ := (H (2 * j + 2)).1 ((D _ (by omega)).2 (by omega))
    have := hk.lt_iff_lt.1 (show k j < k i by omega)
    have := hk.monotone (show j + 1 ≤ i by omega)
    have := hk (show j < j + 1 by omega)
    have := (D (k (j + 1)) (by omega)).1 ((H _).2 ⟨_, rfl⟩)
    omega
  obtain ⟨i, hi⟩ := (H 0).1 (by decide)
  have e0 : k 0 = 0 := by have := hk.monotone (Nat.zero_le i); omega
  have e1 := s 0 (by omega) e0
  have e2 := s 1 (by omega) e1
  have e3 := s 2 (by omega) e2
  have g0 := hc 0
  have g1 := hc 1
  have g2 := hc 2
  simp only [gap, e0, e1, e2, e3, Nat.add_mod _ c] at g0 g1 g2
  have := Nat.mod_lt c (show 6 > 0 by norm_num)
  generalize c % 6 = r at *
  interval_cases r <;> simp at g0 g1 g2
