import OMAStatements.S_oeis_a073503
import Mathlib
open OMA.S_oeis_a073503
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073503.main) := fun h => by
  have := h.2 46 (by norm_num)
  rw [a, show 46 - 1 = Nat.count qualifies 102 by decide +kernel, Nat.nth_count (by decide +kernel)] at this
  norm_num at this
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 46 by norm_num), Real.sqrt_nonneg 46]
