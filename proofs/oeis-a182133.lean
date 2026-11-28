import OMAStatements.S_oeis_a182133

theorem OMA.solution : type_of% @OMA.S_oeis_a182133.main := by
  intro n hp hq hr
  have K (l t a : ℕ) (hl : l.Prime) : a ^ ((l - 1) * t + 1) ≡ a [MOD l] := by
    have := Fact.mk hl
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    by_cases h : (a : ZMod l) = 0
    · simp [h]
    · rw [pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one h, one_pow, one_mul]
  have c {x y} (hx : x.Prime) (hy : y.Prime) (h : x ≠ y) := (Nat.coprime_primes hx hy).2 h
  refine ⟨by ring_nf; omega, Nat.not_prime_mul (by nlinarith) (by omega), fun a =>
    (Nat.modEq_and_modEq_iff_modEq_mul ((c hp hr (by omega)).mul_left (c hq hr (by omega)))).1
      ⟨(Nat.modEq_and_modEq_iff_modEq_mul (c hp hq (by omega))).1 ⟨?_, ?_⟩, ?_⟩⟩
  · convert K _ (13500 * n ^ 2 + 11490 * n + 2445) a hp using 2; simp; ring
  · convert K _ (4500 * n ^ 2 + 3830 * n + 815) a hq using 2; simp; ring
  · convert K _ (2700 * n ^ 2 + 2298 * n + 489) a hr using 2; simp; ring
