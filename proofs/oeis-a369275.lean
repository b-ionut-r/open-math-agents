import OMAStatements.S_oeis_a369275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a369275.main := by
  rintro k ⟨h0, -, h2, -⟩ ⟨-, -, -, g⟩
  push_cast at g
  have e1 := Real.sin_add ((k : ℝ) + 3) 2
  have e2 := Real.sin_sub ((k : ℝ) + 3) 2
  have e3 := Real.sin_add ((k : ℝ) + 2) 2
  have e4 := Real.sin_sub ((k : ℝ) + 2) 2
  ring_nf at e1 e2 e3 e4 h0 h2 g
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 h2) Real.cos_two_neg]
