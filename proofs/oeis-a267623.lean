import OMAStatements.S_oeis_a267623

section Aux
open OMA.S_oeis_a267623

lemma rule_eq (l c r : Bool) : rule l c r = (!c || r) := by
  cases l <;> cases c <;> cases r <;> decide

lemma state_succ (n : ℕ) (x : ℤ) : state (n + 1) x = (!state n x || state n (x + 1)) := by
  simp only [state, step, rule_eq]

lemma state_ge (n : ℕ) : ∀ x, state (n + 1) x = decide (x ≠ -(n : ℤ)) := by
  induction n with
  | zero =>
    intro x
    rw [state_succ]
    simp only [state, initial]
    by_cases h : x = 0 <;> by_cases h2 : x + 1 = 0 <;> simp [h, h2] <;> omega
  | succ n ih =>
    intro x
    rw [state_succ, ih, ih]
    by_cases h : x = -(n : ℤ) <;> by_cases h2 : x + 1 = -(n : ℤ) <;> simp [h, h2] <;> omega

lemma a_val (n : ℕ) (hn : 2 ≤ n) : a n = 10 * a (n - 1) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h : state (m + 2) 0 = true := by
    rw [state_ge (m + 1)]; simp; omega
  show column (m + 2 + 1) = 10 * column (m + 1 + 1) + 1
  rw [column]
  simp [bit, h]

end Aux

open PowerSeries OMA.S_oeis_a267623 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267623.main := by
  have a0 : a 0 = 1 := by
    show column 1 = 1
    simp [column, bit, state, initial]
  have a1 : a 1 = 10 := by
    show column 2 = 10
    have : state 1 0 = false := by rw [state_ge 0]; simp
    show 10 * (10 * 0 + bit (state 0 0)) + bit (state 1 0) = 10
    rw [this]
    simp [bit, state, initial]
  have r (k : ℕ) : a (k + 2) = 10 * a (k + 1) + 1 := by simpa using a_val (k + 2) (by omega)
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simp [r]
    ring
  · simp only [series, map_ofNat]
    ring_nf
    ext n
    rcases n with _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, coeff_succ_mul_X, -eq_intCast, r, a0, a1] <;> ring
