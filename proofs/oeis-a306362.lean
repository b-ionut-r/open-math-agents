import OMAStatements.S_oeis_a306362
import Mathlib.Data.ZMod.Basic
lemma a_odd (k : ℕ) : OMA.S_oeis_a306362.b (2 * k + 1) = ((2 * k + 1 : ℕ) : ℤ) * (2 * (2 * k + 1 : ℕ) + 1) := by
  unfold OMA.S_oeis_a306362.b
  rw [pow_succ, pow_mul]
  push_cast
  norm_num
  exact Int.ediv_eq_of_eq_mul_right (by norm_num) (by ring)

lemma a_even (k : ℕ) : OMA.S_oeis_a306362.b (2 * k) = 1 + 2 * (k : ℤ) + 8 * (k : ℤ) ^ 2 := by
  unfold OMA.S_oeis_a306362.b
  rw [pow_mul]
  norm_num
  exact Int.ediv_eq_of_eq_mul_right (by norm_num) (by ring)

theorem OMA.solution : type_of% @OMA.S_oeis_a306362.main := by
  intro n hp h3
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [a_even]
    intro h
    have := congrArg (Int.cast : ℤ → ZMod 10) (Int.emod_add_mul_ediv (1 + 2 * (k : ℤ) + 8 * (k : ℤ) ^ 2) 10)
    rw [h] at this
    push_cast at this
    rw [show (10 : ZMod 10) = 0 from rfl, zero_mul, add_zero] at this
    revert this
    generalize (k : ZMod 10) = x
    revert x
    decide
  rw [a_odd] at hp h3
  rcases hp.irreducible.isUnit_or_isUnit rfl with hu | hu <;> rw [Int.isUnit_iff] at hu
  · obtain rfl : k = 0 := by omega
    norm_num at h3
  · omega
