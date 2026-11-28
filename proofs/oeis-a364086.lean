import OMAStatements.S_oeis_a364086
open OMA.S_oeis_a364086
theorem OMA.solution : type_of% @OMA.S_oeis_a364086.main := fun k => by
  unfold A002326 HasPrimitiveRoot2
  rw [show 2 * k + 1 - 1 = 2 * k by omega]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  have d : orderOf (2 : ZMod (2 * k + 1)) ∣ (2 * k + 1).totient := orderOf_dvd_of_pow_eq_one (by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2
      (Nat.ModEq.pow_totient (Nat.coprime_two_left.2 (odd_two_mul_add_one k))))
  rw [h] at d
  have p := Nat.totient_pos.2 (by omega : 0 < 2 * k + 1)
  have := Nat.pos_of_dvd_of_pos d p
  have := Nat.le_of_dvd p d
  have := Nat.totient_lt (2 * k + 1) (by omega)
  exact (Nat.totient_eq_iff_prime (by omega)).1 (by omega)
