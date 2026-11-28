import OMAStatements.S_oeis_a002104
open OMA.S_oeis_a002104 Finset

def OMA.P_a002104.b (n : ℕ) : ℕ := ∑ k ∈ range n, n.choose (k + 1) * k.factorial
def OMA.P_a002104.c (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), n.descFactorial k
open OMA.P_a002104

theorem OMA.solution : type_of% @OMA.S_oeis_a002104.main := fun n hn => by
  have ha (n : ℕ) : a n = b n := by
    rw [a, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel, b, Nat.cast_sum]
    exact sum_congr rfl fun k _ => by rw [add_comm 1 k, Nat.add_sub_cancel]
  have hb (n : ℕ) : b (n + 1) = b n + c n := by
    simp only [b, c, Nat.choose_succ_succ, add_mul, sum_add_distrib, sum_range_succ (fun k => n.choose (k + 1) * k.factorial),
      Nat.choose_succ_self, zero_mul, add_zero]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun k _ => by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hc (n : ℕ) : c (n + 1) = (n + 1) * c n + 1 := by
    rw [c, sum_range_succ', c, mul_sum]
    simp only [Nat.succ_descFactorial_succ, Nat.descFactorial_zero]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl, show m + 3 - 3 = m from rfl,
    ha, ha, ha, ha, hb (m + 2), hb (m + 1), hb m, hc (m + 1), hc m]
  push_cast
  ring
