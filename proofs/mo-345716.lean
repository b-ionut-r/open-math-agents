import OMAStatements.S_mo_345716
open OMA.S_mo_345716

theorem OMA.solution : type_of% @OMA.S_mo_345716.main := fun N => by
  obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq N (q := 4) (a := 3) (by norm_num)
    (by norm_num)
  have := Fact.mk hp
  refine ⟨p, 2, hp, hpN, le_rfl, rfl, 0, fun i => if i = 0 then 1 else 0, 0, fun h => ?_, ⟨0, by simp⟩,
    fun x hx => ?_⟩
  · simpa [quadratic, Fin.sum_univ_two] using
      congrArg (MvPolynomial.eval fun i => if i = 0 then (1 : ZMod p) else 0) h
  simp [quadratic, Fin.sum_univ_two] at hx
  simp [linear]
  by_contra h0
  exact ZMod.exists_sq_eq_neg_one_iff.1 ⟨x 1 / x 0, by
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h0 h0)]; linear_combination -hx⟩ hmod
