import OMAStatements.S_mo_371412

theorem OMA.solution : type_of% @OMA.S_mo_371412.main := fun n M k hk hM hp => by
  have : (M.permanent : ZMod 2) = M.det := by
    simp only [Matrix.det_apply, Matrix.permanent, Int.cast_sum, Units.smul_def, Int.cast_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, ZMod.neg_eq_self_mod_two]
  rcases Int.isUnit_iff.1 (IsUnit.of_pow_eq_one (a := M.det) (by rw [← Matrix.det_pow, hM, Matrix.det_one])
    (by omega : k ≠ 0)) with h | h <;> simp [hp, h] at this
