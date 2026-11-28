import OMAStatements.S_oeis_a244628
theorem OMA.solution : type_of% @OMA.S_oeis_a244628.main := by
  intro p hp hm
  have := Fact.mk hp
  have := Fact.mk hp.one_lt
  have h := legendreSym.eq_pow p 2
  rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight, Int.cast_ofNat] at h
  rw [show (p - 1) / 2 = p / 2 by omega, ← ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat, ← h]
  rcases hm with h | h <;> simp [h, show p % 2 = 1 by omega, ZMod.val_neg_of_ne_zero, ZMod.val_one]
