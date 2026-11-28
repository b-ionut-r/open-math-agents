import OMAStatements.S_oeis_a090523
import Mathlib
theorem OMA.solution : type_of% @OMA.S_oeis_a090523.main := fun n hn h0 => by
  have : 6 ≤ n.factorial := Nat.factorial_le (show 3 ≤ n by omega)
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n.factorial / 4) (by omega)
  have := Nat.sInf_mem (s := {p | p.Prime ∧ (n.factorial / p).Prime}) ⟨p, hp, by
    generalize n.factorial = N at *
    have := (Nat.le_div_iff_mul_le hp.pos).2 (by omega : 2 * p ≤ N)
    have := (Nat.div_lt_iff_lt_mul hp.pos).2 (by omega : N < 4 * p)
    interval_cases N / p <;> norm_num⟩
  rw [show sInf _ = 0 from h0] at this
  norm_num at this
