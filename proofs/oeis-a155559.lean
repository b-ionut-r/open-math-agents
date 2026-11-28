import OMAStatements.S_oeis_a155559
import Mathlib

open OMA.S_oeis_a155559 in
theorem OMA.solution : type_of% @OMA.S_oeis_a155559.main := by
  have h (k m : ℕ) : (3 : ZMod (2 ^ m)) ^ 2 ^ (k + 1) = 1 ↔ m ≤ k + 3 := by
    have := padicValNat.pow_two_sub_pow (x := 3) (y := 1) (by norm_num) (by norm_num) (by norm_num)
      (n := 2 ^ (k + 1)) (by positivity) ((Nat.even_pow' (by omega)).2 even_two)
    rw [padicValNat.prime_pow, show 3 + 1 = 2 ^ 2 by rfl, padicValNat.prime_pow] at this
    norm_num at this
    rw [show (3 : ZMod (2 ^ m)) ^ 2 ^ (k + 1) = 1 ↔ ((1 : ℕ) : ZMod (2 ^ m)) = (3 ^ 2 ^ (k + 1) : ℕ) by simp [eq_comm], ZMod.natCast_eq_natCast_iff,
      Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by norm_num)),
      padicValNat_dvd_iff_le (by have := Nat.one_lt_pow (by positivity) (show 1 < 3 by norm_num) (n := 2 ^ (k + 1)); omega)]
    omega
  have o (j : ℕ) : orderOf (3 : ZMod (2 ^ (j + 3))) = 2 ^ (j + 1) := by
    apply orderOf_eq_prime_pow
    · rcases j with _ | j
      · decide
      · rw [h]; omega
    · rw [h]
  intro n
  rcases n with _ | n
  · simp [a, A131577, A090129, o, orderOf_eq_prime_pow (p := 2) (n := 0) (x := (3 : ZMod 4)) (by decide) (by decide)]
  simp only [a, A131577, A090129, o, pow_succ]
  simp
  omega
