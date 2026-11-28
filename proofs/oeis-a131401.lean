import OMAStatements.S_oeis_a131401

theorem OMA.solution : type_of% @OMA.S_oeis_a131401.main := by
  intro n hn
  unfold OMA.S_oeis_a131401.a
  constructor
  · intro h
    by_contra hne
    have := Nat.fib_pos.2 hn
    have hs := Nat.sInf_mem (⟨Nat.fib n, dvd_rfl, fun m hm hmn hd => by
      have := Nat.le_of_dvd (Nat.fib_pos.2 hm) hd
      have := Nat.fib_mono (le_max_right 2 m)
      have := (Nat.fib_lt_fib (le_max_left 2 m)).2 (show max 2 m < n by omega)
      omega⟩ : {d | d ∣ Nat.fib n ∧ ∀ m, 1 ≤ m → m < n → ¬ d ∣ Nat.fib m}.Nonempty)
    rw [h, Set.mem_setOf_eq, zero_dvd_iff] at hs
    omega
  · rintro rfl
    exact Nat.sInf_eq_zero.2 (.inr (Set.eq_empty_of_forall_notMem fun d h => h.2 1 le_rfl one_lt_two h.1))
