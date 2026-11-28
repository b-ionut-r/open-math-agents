import OMAStatements.S_oeis_a196200

-- Credit: @anmolspace. Sándor's 2005 paper credits the witness 39270 to L. Tóth.
open OMA.S_oeis_a196200

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a196200.main) := by
  intro h
  have := h 39270 (by decide)
  rw [show psi 39270 = 2 ^ (8 + 1) * 3 ^ (4 + 1) by decide +kernel, Nat.totient_mul (by decide),
    Nat.totient_prime_pow_succ (by decide), Nat.totient_prime_pow_succ (by decide)] at this
  omega
