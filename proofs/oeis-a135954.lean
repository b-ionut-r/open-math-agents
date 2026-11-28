import OMAStatements.S_oeis_a135954
theorem OMA.solution : type_of% @OMA.S_oeis_a135954.main := fun n ⟨p, hp, h, _⟩ q hq => by
  subst h
  rcases hp.eq_two_or_odd' with rfl | ⟨m, rfl⟩
  · simp at hq
  exact Nat.eq_sq_add_sq_of_isSquare_mod_neg_one (ZMod.isSquare_neg_one_of_dvd (Nat.dvd_of_mem_primeFactors hq)
    (ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime (Nat.fib_two_mul_add_one m) (Nat.fib_coprime_fib_succ m).symm))
