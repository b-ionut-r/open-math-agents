import OMAStatements.S_oeis_a203232
import Mathlib

-- Problem: A203232, the recurrence and generating function of the elementary symmetric function
-- of degree n-1 of the repeating sequence 2, 3, 2, 3, ...
-- Upstream: formal-conjectures statements/oeis-a203232.lean (declaration OMA.S_oeis_a203232.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Proof: two consecutive factors multiply to 6 and add to 5, so the pair (product, symmetric sum)
-- satisfies (p, e) -> (6p, 6e + 5p) every two steps; eliminating p gives the recurrence.

namespace OMA.P_oeis_a203232

open OMA.S_oeis_a203232

theorem digit_pair (n : ℕ) : digit n * digit (n + 1) = 6 ∧ digit n + digit (n + 1) = 5 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h' : (n + 1) % 2 = 1 := by omega
    simp only [digit, h, h']
    norm_num
  · have h' : (n + 1) % 2 = 0 := by omega
    simp only [digit, h, h']
    norm_num

theorem two_step (n : ℕ) :
    products (n + 2) = (6 * (products n).1, 6 * (products n).2 + 5 * (products n).1) := by
  obtain ⟨h1, h2⟩ := digit_pair n
  show (let (p, e) := products (n + 1); (p * digit (n + 1), e * digit (n + 1) + p)) = _
  rw [show products (n + 1) =
      (let (p, e) := products n; (p * digit n, e * digit n + p)) from rfl]
  obtain ⟨p, e⟩ := products n
  simp only [Prod.mk.injEq]
  constructor
  · rw [mul_assoc, h1, mul_comm]
  · linear_combination e * h1 + p * h2

theorem rec4 (k : ℕ) : a (k + 4) = 12 * a (k + 2) - 36 * a k := by
  have e2 := two_step (k + 2)
  have e0 := two_step k
  simp only [a]
  rw [e2, e0]
  simp only
  ring

theorem part1 : ∀ n : ℕ, 4 < n → a n = 12 * a (n - 2) - 36 * a (n - 4) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [show k + 4 - 2 = k + 2 by omega, show k + 4 - 4 = k by omega, rec4]

open PowerSeries in
theorem part2 : ((1 - C 6 * X^2 : ℤ⟦X⟧)^2 * mk a = X^1 + C 5 * X^2 + C 4 * X^3) := by
  simp only [map_ofNat]
  ring_nf
  ext n
  rcases n with _ | _ | _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X,
    ← map_ofNat C, coeff_mul_C, coeff_C_mul, coeff_X_pow_mul', -eq_intCast, rec4, show a 0 = 0 from rfl,
    show a 1 = 1 from rfl, show a 2 = 5 from rfl, show a 3 = 16 from rfl] <;> ring

end OMA.P_oeis_a203232

theorem OMA.solution : type_of% @OMA.S_oeis_a203232.main :=
  ⟨OMA.P_oeis_a203232.part1, OMA.P_oeis_a203232.part2⟩
