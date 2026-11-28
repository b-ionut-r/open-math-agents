import OMAStatements.S_oeis_a341249
import Mathlib
open OMA.S_oeis_a341249
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a341249.main) := fun h => by
  have := (h 2 (by norm_num)).2
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have := Real.sqrt_nonneg 2
  have e : ⌊s * ((2 : ℕ) : ℝ)⌋ = 2 := by rw [Int.floor_eq_iff]; norm_num [s]; nlinarith
  have : a 2 = 6 := by rw [a, e, Int.floor_eq_iff]; norm_num [r]; constructor <;> nlinarith
  simp only [this, r, s] at *; push_cast at *; nlinarith
