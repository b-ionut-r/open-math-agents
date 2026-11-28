import OMAStatements.S_oeis_a083020
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a083020.main) := fun h =>
  Nat.squarefree_iff_prime_squarefree.1 (h 73) 29 (by norm_num) <| (ZMod.natCast_eq_zero_iff _ 841).1 <| by
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, ← Nat.mod_add_div (3 ^ 73) 812, pow_add, pow_mul,
      show (3 : ZMod 841) ^ 812 = 1 by decide +kernel, one_pow, mul_one]
    decide +kernel
