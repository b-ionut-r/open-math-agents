import OMAStatements.S_oeis_a097204
import Mathlib

open OMA.S_oeis_a097204 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a097204.main := fun n hn => by
  let v (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (n.descFactorial k : ℤ)
  have ha (n : ℕ) : a n = v n - 2 ^ n := by
    rw [a, show (2 : ℤ) ^ n = ((∑ k ∈ range (n + 1), n.choose k : ℕ) : ℤ) by rw [Nat.sum_range_choose]; norm_num,
      Nat.cast_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  have hv (n : ℕ) : v (n + 1) = (n + 1) * v n + 1 := by
    simp only [v, sum_range_succ' _ (n + 1), mul_sum, Nat.succ_descFactorial_succ]
    push_cast
    simp [mul_comm]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 from rfl, show m + 4 - 2 = m + 2 from rfl, show m + 4 - 3 = m + 1 from rfl,
    show m + 4 - 4 = m from rfl, ha, ha, ha, ha, ha, show m + 4 = m + 3 + 1 from rfl, hv, hv, hv, hv]
  push_cast
  ring
