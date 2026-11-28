import OMAStatements.S_oeis_a300657
import Mathlib

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_oeis_a300657.main := by
  intro n hn
  rw [OMA.S_oeis_a300657.a, OMA.S_oeis_a300657.b, ← Nat.cons_self_properDivisors (by omega), Finset.sum_cons,
    add_eq_left, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have hq := Nat.minFac_prime hc.1
    have := h _ (Nat.mem_properDivisors.2 ⟨Nat.minFac_dvd n, (Nat.minFac_le (by omega)).lt_of_ne fun e => hc.2 (e ▸ hq)⟩)
    rw [sigma_one_apply, hq.sum_divisors, Nat.add_mod_left, Nat.mod_eq_of_lt hq.one_lt] at this
    omega
  · rintro (rfl | hp) d hd
    · simp at hd
    · simp [hp.properDivisors] at hd
      simp [hd]
