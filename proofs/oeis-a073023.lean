import OMAStatements.S_oeis_a073023
import Mathlib
set_option maxRecDepth 35000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073023.main) := fun h => by
  have := h 102 (by norm_num)
  rw [show ∑ k ∈ Finset.Icc 1 102, OMA.S_oeis_a073023.a k = 1025 by
    unfold OMA.S_oeis_a073023.a; decide +kernel] at this
  have : ((102 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 102 ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 102) ((3 : ℝ) / 2)]
