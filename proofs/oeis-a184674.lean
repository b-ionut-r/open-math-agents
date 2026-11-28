import OMAStatements.S_oeis_a184674
import Mathlib

open OMA.S_oeis_a184674 in
theorem OMA.solution : type_of% @OMA.S_oeis_a184674.main := by
  intro n hn
  obtain ⟨q, r, hr, e⟩ : ∃ q r, r < 2 ∧ n ^ 2 = 4 * q + r := ⟨n ^ 2 / 4, n ^ 2 % 4, by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> ring_nf <;> omega, by omega⟩
  have e' : (n : ℚ) ^ 2 = 4 * q + r := by exact_mod_cast e
  have hr' : (r : ℚ) ≤ 1 := by exact_mod_cast (by omega : r ≤ 1)
  have n2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have t : ((n : ℚ) / 2 - 1 / (2 * n)) ^ 2 = n ^ 2 / 4 - 1 / 2 + 1 / (4 * n ^ 2) := by field_simp; ring
  have t1 : 1 / (4 * (n : ℚ) ^ 2) ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have t2 : 0 < 1 / (4 * (n : ℚ) ^ 2) := by positivity
  simp only [a, b, Nat.cast_sub (by omega : 1 ≤ n), t]
  rw [(Int.floor_eq_iff (z := q - 1)).2 (by push_cast; constructor <;> linarith),
    (Int.floor_eq_iff (z := n + q - 1)).2 (by push_cast; constructor <;> nlinarith)]
  ring
