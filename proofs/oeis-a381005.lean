import OMAStatements.S_oeis_a381005
import Mathlib
open OMA.S_oeis_a381005
theorem OMA.solution : type_of% @OMA.S_oeis_a381005.main := fun n hn => by
  have : 2 ^ (4 * n) = 2 ^ 2 * 2 ^ (4 * n - 2) := by rw [← pow_add]; congr 1; omega
  have : 2 ^ (2 * n) ≤ 2 ^ (4 * n - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 2 ∣ 2 ^ (2 * n) := dvd_pow_self 2 (by omega)
  have : 2 ∣ 2 ^ (4 * n - 2) := dvd_pow_self 2 (by omega)
  have : 0 < 2 ^ (2 * n) := by positivity
  have hB : B n + C n = 2 ^ (4 * n + 1) := by unfold B C; rw [pow_succ]; omega
  have hC : Odd (C n) := by unfold C; rw [Nat.odd_iff]; omega
  have g := Nat.gcd_dvd_right (Nat.gcd (A n) (B n)) (C n)
  have c : Nat.gcd (2 ^ (4 * n + 1)) (C n) = 1 := (Nat.coprime_two_left.2 hC).pow_left _
  exact Nat.dvd_one.1 (c ▸ Nat.dvd_gcd (hB ▸ dvd_add ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)) g) g)
