import OMAStatements.S_oeis_a372313
import Mathlib.Data.Nat.Factorization.Basic

open OMA.S_oeis_a372313 in
theorem OMA.solution : type_of% @OMA.S_oeis_a372313.main := by
  intro n _ hrow k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · exact hrow
    have hx := ih (by omega)
    change transform (entry n (k + 1) + (2 * n - 1)) % 100 = 33
    change (2 * n - 1) % 100 = 33 at hrow
    have h6 : (entry n (k + 1) + (2 * n - 1)) % 100 = 66 := by omega
    generalize entry n (k + 1) + (2 * n - 1) = x at *
    have he : x.factorization 2 = 1 := by
      rw [show x = 2 * (x / 2) by omega, Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
        Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by omega)]
    simp only [transform, he, pow_one]
    omega
