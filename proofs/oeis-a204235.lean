import OMAStatements.S_oeis_a204235

open Matrix OMA.S_oeis_a204235 in
theorem OMA.solution : type_of% @OMA.S_oeis_a204235.main := by
  intro n hn
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> decide⟩
  by_contra c
  have e : ((a n : ℕ) : ZMod 2) = ((toep n).map (Nat.cast : ℕ → ZMod 2)).det := by
    rw [a, permanent, det_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, ZMod.neg_eq_self_mod_two]
  rw [det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) (by simp [Fin.ext_iff])
    (funext fun k => by simp only [map_apply, toep, of_apply]; rw [ZMod.natCast_eq_natCast_iff']; simp only [Nat.cast_ofNat]; omega),
    ZMod.natCast_eq_zero_iff] at e
  exact Nat.not_even_iff_odd.2 h (even_iff_two_dvd.2 e)
