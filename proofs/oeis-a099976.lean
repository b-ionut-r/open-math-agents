import OMAStatements.S_oeis_a099976
open OMA.S_oeis_a099976

theorem OMA.solution : type_of% @OMA.S_oeis_a099976.main := fun n hn => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := Nat.succ_mul_centralBinom_succ (2 * m + 1)
  have h2 := Nat.succ_mul_centralBinom_succ (2 * m + 2)
  rw [show a (m + 1) = (2 * m + 3).centralBinom by rw [a, Nat.centralBinom_eq_two_mul_choose]; congr 1; omega,
    show a (m + 1 - 1) = (2 * m + 1).centralBinom by rw [a, Nat.centralBinom_eq_two_mul_choose]; congr 1; omega]
  zify at h1 h2
  push_cast at h1 h2 ⊢
  linear_combination ((m : ℤ) + 1) * h2 + (4 * (m : ℤ) + 5) * h1
