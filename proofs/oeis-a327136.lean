import OMAStatements.S_oeis_a327136
import Mathlib

open OMA.S_oeis_a327136 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327136.main) := by
  intro h
  obtain ⟨l, u⟩ := h 0
  simp at l u
  have a : (1 : ℝ) < term 0 := by linarith [Real.pi_gt_three]
  have b : (term 0 : ℝ) < 2 := by linarith [Real.pi_lt_d4]
  norm_cast at a b
  omega
