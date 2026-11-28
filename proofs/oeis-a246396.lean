import OMAStatements.S_oeis_a246396
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a246396.main := by
  intro t ⟨h0, h1⟩
  have := Real.pi_gt_three
  have e (x a : ℝ) : Real.cos (x - a) + Real.cos (x + a) = 2 * Real.cos x * Real.cos a := by
    rw [Real.cos_sub, Real.cos_add]; ring
  have c (a : ℝ) (h : 0 < a) (h' : a ≤ 3 / 2) : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 := e (t + 1 / 2) (1 / 2)
  have h3 := e (t + 1 / 2) (3 / 2)
  have := c (1 / 2) (by norm_num) (by norm_num)
  have := c (3 / 2) (by norm_num) (by norm_num)
  ring_nf at h0 h1 h2 h3
  have : Real.cos (1 / 2 + t) ≤ 0 := by nlinarith
  rcases le_or_gt (Real.cos (2 + t)) 0 with h | h
  · left; refine ⟨?_, ?_⟩ <;> push_cast <;> ring_nf <;> assumption
  · right
    obtain _ | t := t
    · norm_num at h0
    refine ⟨by omega, ?_, ?_⟩ <;> push_cast at * <;> ring_nf at * <;> nlinarith
