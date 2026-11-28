import OMAStatements.S_oeis_a330408
open OMA.S_oeis_a330408 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330408.main) := by
  intro h
  have := h 19 (by norm_num)
  have h1 : (7 / 2 : ℝ) ≤ √19 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : √19 < 9 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have r : round √19 = 4 := by
    rw [round_eq, Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
  rw [show A 19 19 = 95 by decide] at this
  norm_num [b, r] at this
