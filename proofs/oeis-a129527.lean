import OMAStatements.S_oeis_a129527
import Mathlib

open OMA.S_oeis_a129527

theorem OMA.solution : type_of% @OMA.S_oeis_a129527.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  rintro hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a]
  split_ifs with he
  · have : oddPart ((k + 1) / 2) = oddPart (k + 1) :=
      Nat.ordCompl_div_of_dvd Nat.prime_two (Nat.dvd_of_mod_eq_zero he)
    have : oddPart ((k + 1) / 2) ≤ (k + 1) / 2 := Nat.ordCompl_le _ 2
    rw [ih _ (by omega) (by omega)]
    omega
  · simp [oddPart, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ k + 1)]
    omega
