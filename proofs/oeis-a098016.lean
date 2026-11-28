import OMAStatements.S_oeis_a098016
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a098016.main := by
  rintro x ⟨q, hq, h⟩
  have m : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have := m (lt_add_one x)
  rw [← Nat.nth_count hq] at h
  have := m.monotone (a := Nat.count Nat.Prime q) (b := x)
  have := m.monotone (a := x + 1) (b := Nat.count Nat.Prime q)
  omega
