import OMAStatements.S_oeis_a007051
import Mathlib
open OMA.S_oeis_a007051
theorem OMA.solution : type_of% @OMA.S_oeis_a007051.main := fun s h1 hs n hn => by
  induction n, hn using Nat.le_induction with
  | base => rw [h1]; norm_num [a]
  | succ n hn ih =>
    obtain ⟨k, hk⟩ := (by decide : Odd 3).pow (n := n)
    have := Nat.one_lt_pow (n := n) (by omega) (by norm_num : 1 < 3)
    have h : a (n + 1) + 1 = 3 * a n := by unfold a; rw [pow_succ]; omega
    have : (2 : ℚ) ≤ a n := by exact_mod_cast (by unfold a; omega : 2 ≤ a n)
    rw [hs _ (by omega), Nat.add_sub_cancel, ih, show (a (n + 1) : ℚ) = 3 * a n - 1 by
      have := congrArg (Nat.cast (R := ℚ)) h; push_cast at this; linarith]
    have := div_pos (by linarith : (0 : ℚ) < a n) (by linarith : (0 : ℚ) < a n - 1)
    rw [div_eq_div_iff (by linarith) (by linarith)]
    linear_combination 3 * div_mul_cancel₀ (a n : ℚ) (by linarith : (a n : ℚ) - 1 ≠ 0)
