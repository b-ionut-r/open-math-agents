import OMAStatements.S_oeis_a174349
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a174349.main := by
  rintro (_ | _ | i) hi
  · omega
  · simp [OMA.S_oeis_a174349.row, OMA.S_oeis_a174349.prime, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    omega
  have hsm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h3 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (i + 1) := hsm (by omega)
  have h4 : Nat.nth Nat.Prime (i + 1) < Nat.nth Nat.Prime (i + 1 + 1) := hsm (by omega)
  have := (Nat.prime_nth_prime (i + 1)).eq_two_or_odd
  have := (Nat.prime_nth_prime (i + 1 + 1)).eq_two_or_odd
  rw [Nat.nth_prime_zero_eq_two] at h3
  simp only [OMA.S_oeis_a174349.row, OMA.S_oeis_a174349.prime, Set.mem_ofPred_eq, Nat.add_sub_cancel]
  exact iff_of_true ⟨(Nat.nth Nat.Prime (i + 1 + 1) - Nat.nth Nat.Prime (i + 1)) / 2, by omega, by omega, by omega⟩ (by omega)
