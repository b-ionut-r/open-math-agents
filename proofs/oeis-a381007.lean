import OMAStatements.S_oeis_a381007
import Mathlib

open OMA.S_oeis_a381007 in
theorem OMA.solution : type_of% @OMA.S_oeis_a381007.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 2 ^ (4 * m) := ⟨_, rfl⟩
  have hC : hyp (m + 1) = 20 * z + 4 * 2 ^ (2 * m) + 1 := by
    unfold hyp; rw [show 4 * (m + 1) - 2 = 4 * m + 2 by omega, hz]; ring
  have hB : legB (m + 1) + hyp (m + 1) = 32 * z := by
    have : 2 ^ (2 * m) ≤ z := hz ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 0 < z := hz ▸ by positivity
    rw [hC]; unfold legB; rw [show 4 * (m + 1) - 2 = 4 * m + 2 by omega, hz] at *
    rw [show 2 ^ (4 * (m + 1)) = 16 * 2 ^ (4 * m) by ring, show 2 ^ (4 * m + 2) = 4 * 2 ^ (4 * m) by ring,
      show 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) by ring]
    omega
  set g := Nat.gcd (Nat.gcd (legA (m + 1)) (legB (m + 1))) (hyp (m + 1))
  have hdC : g ∣ hyp (m + 1) := Nat.gcd_dvd_right _ _
  have hd : g ∣ 2 ^ 5 * 2 ^ (4 * m) := by
    rw [← hz, show 2 ^ 5 * z = legB (m + 1) + hyp (m + 1) by omega]
    exact Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) hdC
  rw [← pow_add] at hd
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  rcases k with _ | k
  · simpa using hk
  · have := Nat.dvd_trans (hk ▸ dvd_pow_self 2 (by omega) : 2 ∣ g) hdC
    omega
