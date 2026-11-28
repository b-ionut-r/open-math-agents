import OMAStatements.S_oeis_a262826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a262826.main := by
  intro n hn
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  have hv : v + 1 ≤ 2 ^ v * m := by have := @Nat.lt_two_pow_self v; nlinarith [hm.pos]
  obtain ⟨K, hK⟩ : (2 : ℤ) ^ (2 ^ v * m + v + 1) ∣
      ∑ d ∈ (2 ^ v * m).properDivisors, -(-1 : ℤ) ^ d * 2 ^ ((2 ^ v * m) ^ 2 / d) * d := by
    refine Finset.dvd_sum fun d hd => (Dvd.dvd.mul_left (pow_dvd_pow 2 ?_) _).mul_right _
    obtain ⟨⟨k, hk⟩, h⟩ := Nat.mem_properDivisors.1 hd
    have : 2 ≤ k := by by_contra; interval_cases k <;> omega
    rw [sq, hk, show d * k * (d * k) = d * (k * (d * k)) by ring,
      Nat.mul_div_cancel_left _ (Nat.pos_of_mem_properDivisors hd)]
    nlinarith
  refine ⟨-(-1) ^ (2 ^ v * m) * m + 2 * K, ((Odd.pow (by decide)).neg.mul (by exact_mod_cast hm)).add_even (even_two_mul K), ?_⟩
  rw [OMA.S_oeis_a262826.a, ← Nat.cons_self_properDivisors (by positivity), Finset.sum_cons, hK,
    sq, Nat.mul_div_cancel _ (by positivity), padicValNat.mul (by positivity) hm.pos.ne',
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm.not_two_dvd_nat]
  push_cast
  ring
