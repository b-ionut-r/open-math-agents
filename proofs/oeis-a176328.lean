import OMAStatements.S_oeis_a176328
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a176328.main := by
  intro n
  have h := Polynomial.bernoulli_eval_one_add (2 * n + 1) 1
  rw [Polynomial.bernoulli_eval_one, one_add_one_eq_two] at h
  rw [OMA.S_oeis_a176328.a, h, Polynomial.bernoulli_eval_one]
  rcases n with _ | n
  · norm_num [bernoulli'_one]
  rw [bernoulli'_eq_zero_of_odd ⟨n + 1, rfl⟩ (by omega), pow_succ, pow_mul]
  have := Rat.num_div_eq_of_coprime (a := -(2 * (n + 1 : ℤ) + 1)) (b := 2) two_pos
    (Nat.coprime_two_right.2 (Int.natAbs_odd.2 ⟨-n - 2, by ring⟩))
  push_cast at this ⊢
  rw [← this]
  ring_nf
