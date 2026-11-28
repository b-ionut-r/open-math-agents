import OMAStatements.S_oeis_a341254
import Mathlib

open OMA.S_oeis_a341254 in
theorem OMA.solution : type_of% @OMA.S_oeis_a341254.main := by
  intro n hn
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h2 : (2 : ℝ) < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have h3 : √5 < 5 / 2 := by rw [Real.sqrt_lt'] <;> norm_num
  have hr : r ^ 2 = 2 * r + 1 / 4 := by unfold r; nlinarith
  have hr0 : 2 < r := by unfold r; linarith
  have hr1 : r < 9 / 4 := by unfold r; linarith
  have hi : Irrational r := by
    unfold r
    simpa using ((show Irrational √5 by norm_num).natCast_add 2).div_natCast (m := 2) (by decide)
  obtain ⟨m, hm⟩ : ∃ m, ⌊r * n⌋ = m := ⟨_, rfl⟩
  have e0 : (m : ℝ) < r * n := hm ▸ (Int.floor_le _).lt_of_ne ((hi.mul_natCast (by omega)).ne_int _).symm
  have e1 := hm ▸ Int.lt_floor_add_one (r * n)
  have k : r * m = 2 * m + n / 4 - (r - 2) * (r * n - m) := by linear_combination n * hr
  have p1 := mul_pos (sub_pos.2 hr0) (sub_pos.2 e0)
  have p2 : (r - 2) * (r * n - m) < 1 / 4 := by nlinarith
  have ha : a n = ⌊r * m⌋ := by rw [a, hm]
  obtain ⟨q, rfl | rfl | rfl | rfl⟩ : ∃ q, n = 4 * q ∨ n = 4 * q + 1 ∨ n = 4 * q + 2 ∨ n = 4 * q + 3 :=
    ⟨n / 4, by omega⟩
  · rw [ha, show ⌊r * m⌋ = 2 * m + q - 1 from Int.floor_eq_iff.2 (by push_cast at *; constructor <;> linarith)]
    push_cast at *; constructor <;> nlinarith
  all_goals
    rw [ha, show ⌊r * m⌋ = 2 * m + q from Int.floor_eq_iff.2 (by push_cast at *; constructor <;> linarith)]
    push_cast at *; constructor <;> nlinarith
