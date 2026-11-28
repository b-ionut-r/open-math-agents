import OMAStatements.S_oeis_a173524
import Mathlib
open OMA.S_oeis_a173524
theorem OMA.solution : type_of% @OMA.S_oeis_a173524.main := by
  have F (k r q : ℕ) (hr : r < 4 ^ k) (hq : q < 4) : A053737 (r + 4 ^ k * q) = A053737 r + q := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ((Nat.digits_length_le_iff (by norm_num) _).2 hr)
    rcases q with _ | m
    · simp
    rw [A053737, A053737, ht, ← Nat.digits_append_zeroes_append_digits (by norm_num) (by omega),
      Nat.digits_of_lt 4 (m + 1) (by omega) hq]
    simp
  have L (k j : ℕ) (h : j < 3 * 4 ^ k) : A053737 (4 ^ k + j) = 1 + A053737 j := by
    have m := Nat.mod_lt j (by positivity : 0 < 4 ^ k)
    have : j / 4 ^ k < 3 := Nat.div_lt_of_lt_mul (by linarith)
    rw [← Nat.mod_add_div j (4 ^ k), add_left_comm, ← mul_one_add, F _ _ _ m (by omega), F _ _ _ m (by omega)]
    omega
  have e (n : ℕ) : a (n + 1) = 1 + A053737 n := by
    have := Nat.lt_pow_self (by norm_num : 1 < 4) (n := n + 1)
    rw [a, Nat.add_sub_assoc (by omega), Nat.add_sub_cancel, L _ _ (by omega)]
  refine ⟨fun n hn => ⟨n, fun k hk => ?_⟩, fun k j h => by rw [rowEntry, L _ _ h, e], by simp [e, A053737],
    fun i j hj => ?_⟩
  · have := Nat.lt_pow_self (by norm_num : 1 < 4) (n := k)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_assoc (by omega), Nat.add_sub_cancel, e, L _ _ (by omega)]
  · rw [e, e, A053737, A053737]
    rcases Nat.eq_zero_or_pos (4 * i + j) with h | h
    · simp [show i = 0 by omega, show j = 0 by omega]
    simp [Nat.digits_def' (by norm_num : 1 < 4) h, show (4 * i + j) % 4 = j by omega, show (4 * i + j) / 4 = i by omega]
    omega
