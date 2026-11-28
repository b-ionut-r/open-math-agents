import OMAStatements.S_oeis_a014137
open OMA.S_oeis_a014137

theorem OMA.solution : type_of% @OMA.S_oeis_a014137.main := fun n hn => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : (m + 3) * catalan (m + 2) = (m + 2).centralBinom := succ_mul_catalan_eq_centralBinom _
  have h2 : (m + 2) * catalan (m + 1) = (m + 1).centralBinom := succ_mul_catalan_eq_centralBinom _
  have h3 : (m + 2) * (m + 2).centralBinom = 2 * (2 * m + 3) * (m + 1).centralBinom :=
    Nat.succ_mul_centralBinom_succ _
  have e : ((m : ℤ) + 3) * catalan (m + 2) = (4 * m + 6) * catalan (m + 1) :=
    mul_left_cancel₀ (by positivity : (m : ℤ) + 2 ≠ 0) (by
      zify at h1 h2 h3; linear_combination (m + 2 : ℤ) * h1 + h3 - (4 * m + 6 : ℤ) * h2)
  show _ * a (m + 2) + _ * a (m + 1) + _ * a m = 0
  simp only [a, Finset.sum_range_succ]
  push_cast
  linear_combination e
