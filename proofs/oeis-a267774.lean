import OMAStatements.S_oeis_a267774

namespace OMA.S_oeis_a267774

open PowerSeries






/-- Barker's conjectures. -/
def Conjecture : Prop :=
  (∀ n : ℕ, 3 < n → (a n : ℤ) = 7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3)) ∧
  A = (1 - X + X ^ 2 - 4 * X ^ 3) * ((1 - X) * (1 - 2 * X) * (1 - 4 * X))⁻¹

/-- The pattern from row 1 on: every cell ON except cell `1`. -/
def pat : ℤ → Bool := fun x => decide (x ≠ 1)

theorem state_one : state 207 1 = pat := by
  funext x
  simp only [state, step, pat]
  rcases (show x ≤ -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ 2 ≤ x by omega) with h | h | h | h | h
  · rw [decide_eq_false (show x - 1 ≠ 0 by omega), decide_eq_false (show x ≠ 0 by omega),
      decide_eq_false (show x + 1 ≠ 0 by omega), decide_eq_true (show x ≠ 1 by omega)]
    decide
  · subst h; decide
  · subst h; decide
  · subst h; decide
  · rw [decide_eq_false (show x - 1 ≠ 0 by omega), decide_eq_false (show x ≠ 0 by omega),
      decide_eq_false (show x + 1 ≠ 0 by omega), decide_eq_true (show x ≠ 1 by omega)]
    decide

theorem step_pat : step 207 pat = pat := by
  funext x
  simp only [step, pat]
  rcases (show x ≤ -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ 3 ≤ x by omega) with h | h | h | h | h
  · rw [decide_eq_true (show x - 1 ≠ 1 by omega), decide_eq_true (show x ≠ 1 by omega),
      decide_eq_true (show x + 1 ≠ 1 by omega)]
    decide
  · subst h; decide
  · subst h; decide
  · subst h; decide
  · rw [decide_eq_true (show x - 1 ≠ 1 by omega), decide_eq_true (show x ≠ 1 by omega),
      decide_eq_true (show x + 1 ≠ 1 by omega)]
    decide

theorem state_ge (n : ℕ) (hn : 1 ≤ n) : state 207 n = pat := by
  induction n, hn using Nat.le_induction with
  | base => exact state_one
  | succ n hn ih => rw [show state 207 (n + 1) = step 207 (state 207 n) from rfl, ih, step_pat]

theorem geom_two (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- `a(n) + 2^(n-1) + 1 = 2^(2n+1)` for `n >= 1`. -/
theorem a_ge (n : ℕ) (hn : 1 ≤ n) : a n + 2 ^ (n - 1) + 1 = 2 ^ (2 * n + 1) := by
  rw [a, rowValue, state_ge n hn]
  have hsplit : ∀ i ∈ Finset.range (2 * n + 1),
      (pat ((n : ℤ) - i)).toNat * 2 ^ i + (if i = n - 1 then 2 ^ i else 0) = 2 ^ i := by
    intro i hi
    by_cases h : i = n - 1
    · rw [if_pos h, pat, decide_eq_false (show ¬((n : ℤ) - (i : ℤ) ≠ 1) by omega)]
      simp
    · rw [if_neg h, pat, decide_eq_true (show (n : ℤ) - (i : ℤ) ≠ 1 by omega)]
      simp
  have hs : ∑ i ∈ Finset.range (2 * n + 1),
      ((pat ((n : ℤ) - i)).toNat * 2 ^ i + (if i = n - 1 then 2 ^ i else 0)) =
      ∑ i ∈ Finset.range (2 * n + 1), 2 ^ i := Finset.sum_congr rfl hsplit
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (2 * n + 1)) (n - 1),
    if_pos (Finset.mem_range.2 (by omega))] at hs
  have hg := geom_two (2 * n + 1)
  omega

theorem a_int (n : ℕ) (hn : 1 ≤ n) : (a n : ℤ) = 2 ^ (2 * n + 1) - 1 - 2 ^ (n - 1) := by
  have h := a_ge n hn
  have h' : ((a n + 2 ^ (n - 1) + 1 : ℕ) : ℤ) = ((2 ^ (2 * n + 1) : ℕ) : ℤ) := by rw [h]
  push_cast at h'
  linarith

theorem a0 : a 0 = 1 := by decide

theorem recurrence (n : ℕ) (hn : 3 < n) :
    (a n : ℤ) = 7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [a_int _ (by omega), a_int _ (by omega), a_int _ (by omega), a_int _ (by omega)]
  simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 3 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega,
    show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
  ring

theorem gf_mul : A * ((1 - X) * (1 - 2 * X) * (1 - 4 * X)) = 1 - X + X ^ 2 - 4 * X ^ 3 := by
  have r (k : ℕ) : (a (k + 4) : ℚ) = 7 * a (k + 3) - 14 * a (k + 2) + 8 * a (k + 1) := by
    have h := recurrence (k + 4) (by omega)
    simp at h
    exact_mod_cast h
  have e1 : a 1 = 6 := by have := a_ge 1 le_rfl; norm_num at this; omega
  have e2 : a 2 = 29 := by have := a_ge 2 (by norm_num); norm_num at this; omega
  have e3 : a 3 = 123 := by have := a_ge 3 (by norm_num); norm_num at this; omega
  simp only [A]
  ring_nf
  ext n
  rcases n with _ | _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, coeff_succ_mul_X, coeff_X_pow_mul', coeff_succ_X_mul, coeff_C_mul, r, a0, e1, e2, e3] <;> ring

theorem proof : Conjecture := by
  refine ⟨recurrence, ?_⟩
  have h0 : constantCoeff ((1 - X) * (1 - 2 * X) * (1 - 4 * X) : ℚ⟦X⟧) ≠ 0 := by simp
  rw [← gf_mul, mul_assoc, PowerSeries.mul_inv_cancel _ h0, mul_one]

/-- Control: the first terms listed in the entry. -/
theorem a_values : a 1 = 6 ∧ a 2 = 29 ∧ a 3 = 123 ∧ a 4 = 503 ∧ a 5 = 2031 := by
  have h1 := a_ge 1 le_rfl
  have h2 := a_ge 2 (by norm_num)
  have h3 := a_ge 3 (by norm_num)
  have h4 := a_ge 4 (by norm_num)
  have h5 := a_ge 5 (by norm_num)
  norm_num at h1 h2 h3 h4 h5
  omega

end OMA.S_oeis_a267774

theorem OMA.solution : type_of% @OMA.S_oeis_a267774.main :=
  OMA.S_oeis_a267774.proof
