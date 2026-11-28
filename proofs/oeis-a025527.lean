import OMAStatements.S_oeis_a025527
open OMA.S_oeis_a025527

theorem OMA.solution : type_of% @OMA.S_oeis_a025527.main := fun p _ => by
  set m := p - 1
  have hd : L m ∣ m.factorial := Finset.lcm_dvd fun d hd =>
    Nat.dvd_factorial (Finset.mem_Icc.1 hd).1 (Finset.mem_Icc.1 hd).2
  have hL := Nat.pos_of_dvd_of_pos hd m.factorial_pos
  have e : m.factorial.primeFactors = (L m).primeFactors := by
    ext q
    simp only [Nat.mem_primeFactors, ne_eq, m.factorial_ne_zero, hL.ne', not_false_eq_true,
      and_true, and_congr_right_iff]
    exact fun hq => ⟨fun h => Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨hq.pos, hq.dvd_factorial.1 h⟩),
      (·.trans hd)⟩
  obtain ⟨k, hk⟩ := hd
  have : m.factorial.totient = (L m).totient * k := by
    have h : (m.factorial.totient : ℚ) = (L m).totient * k := by
      rw [Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors, e, hk]; push_cast; ring
    exact_mod_cast h
  rw [this, hk, Nat.mul_div_cancel_left _ hL, Nat.mul_div_cancel_left _ (Nat.totient_pos.2 hL)]
