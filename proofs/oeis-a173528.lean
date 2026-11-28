import OMAStatements.S_oeis_a173528
import Mathlib
open OMA.S_oeis_a173528
theorem OMA.solution : type_of% @OMA.S_oeis_a173528.main := fun n _ => ⟨n, fun k hk => by
  have : n - 1 < 8 ^ k := by have := Nat.lt_pow_self (by norm_num : 1 < 8) (n := k); omega
  refine ⟨by omega, ?_⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ((Nat.digits_length_le_iff (by norm_num) _).2 this)
  have := Nat.digits_append_zeroes_append_digits (b := 8) (k := t) (n := n - 1) (by norm_num) one_pos
  rw [mul_one, ← ht] at this
  rw [rowEntry, a, A053829, A053829, add_comm (8 ^ k), ← this]
  simp [add_comm]⟩
