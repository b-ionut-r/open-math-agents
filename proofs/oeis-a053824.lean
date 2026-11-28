import OMAStatements.S_oeis_a053824
import Mathlib
open OMA.S_oeis_a053824
theorem OMA.solution : type_of% @OMA.S_oeis_a053824.main := by
  have F (k r q : ℕ) (hr : r < 5 ^ k) (hq : q < 5) : a (r + 5 ^ k * q) = a r + q := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ((Nat.digits_length_le_iff (by norm_num) _).2 hr)
    rcases q with _ | m
    · simp
    rw [a, a, ht, ← Nat.digits_append_zeroes_append_digits (by norm_num) (by omega),
      Nat.digits_of_lt 5 (m + 1) (by omega) hq]
    simp
  have L (k j : ℕ) (h : j < 4 * 5 ^ k) : rowEntry k j = 1 + a j := by
    have m := Nat.mod_lt j (by positivity : 0 < 5 ^ k)
    have : j / 5 ^ k < 4 := Nat.div_lt_of_lt_mul (by linarith)
    rw [rowEntry, ← Nat.mod_add_div j (5 ^ k), add_left_comm, ← mul_one_add, F _ _ _ m (by omega),
      F _ _ _ m (by omega)]
    omega
  refine ⟨fun k j h => by rw [L _ _ h, L _ _ (by rw [pow_succ]; omega)], fun n _ => ⟨n, fun k hk => ?_⟩⟩
  have := Nat.lt_pow_self (by norm_num : 1 < 5) (n := k)
  exact ⟨by omega, L _ _ (by omega)⟩
