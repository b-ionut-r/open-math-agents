import OMAStatements.S_oeis_a267941

namespace OMA.S_oeis_a267941

open PowerSeries






/-- Barker's conjectures and the empirical closed form. -/
def Conjecture : Prop :=
  (∀ n : ℕ, 3 < n → (a n : ℤ) = 5 * a (n - 1) - 4 * a (n - 2)) ∧
  A = (1 - 2 * X + 20 * X ^ 2 - 16 * X ^ 3) * ((1 - X) * (1 - 4 * X))⁻¹ ∧
  (∀ n : ℕ, 1 < n → a n = 2 ^ (2 * n + 1) - 1)

theorem state_one : state 253 1 = fun x => decide (x ≠ -1) := by
  funext x
  simp only [state, step]
  rcases (show x ≤ -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ 2 ≤ x by omega) with h | h | h | h | h
  · rw [decide_eq_false (show x - 1 ≠ 0 by omega), decide_eq_false (show x ≠ 0 by omega),
      decide_eq_false (show x + 1 ≠ 0 by omega), decide_eq_true (show x ≠ -1 by omega)]
    decide
  · subst h; decide
  · subst h; decide
  · subst h; decide
  · rw [decide_eq_false (show x - 1 ≠ 0 by omega), decide_eq_false (show x ≠ 0 by omega),
      decide_eq_false (show x + 1 ≠ 0 by omega), decide_eq_true (show x ≠ -1 by omega)]
    decide

theorem state_two : state 253 2 = fun _ => true := by
  funext x
  rw [show state 253 2 = step 253 (state 253 1) from rfl, state_one]
  simp only [step]
  rcases (show x ≤ -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ 1 ≤ x by omega) with h | h | h | h | h
  · rw [decide_eq_true (show x - 1 ≠ -1 by omega), decide_eq_true (show x ≠ -1 by omega),
      decide_eq_true (show x + 1 ≠ -1 by omega)]
    decide
  · subst h; decide
  · subst h; decide
  · subst h; decide
  · rw [decide_eq_true (show x - 1 ≠ -1 by omega), decide_eq_true (show x ≠ -1 by omega),
      decide_eq_true (show x + 1 ≠ -1 by omega)]
    decide

theorem state_ge (n : ℕ) (hn : 2 ≤ n) : state 253 n = fun _ => true := by
  induction n, hn using Nat.le_induction with
  | base => exact state_two
  | succ n hn ih =>
    funext x
    rw [show state 253 (n + 1) = step 253 (state 253 n) from rfl, ih]
    simp only [step, Bool.toNat_true]
    decide

theorem geom_two (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem a_ge (n : ℕ) (hn : 2 ≤ n) : a n = 2 ^ (2 * n + 1) - 1 := by
  rw [a, rowValue, state_ge n hn]
  simp only [Bool.toNat_true, one_mul]
  have := geom_two (2 * n + 1)
  omega

theorem a0 : a 0 = 1 := by decide
theorem a1 : a 1 = 3 := by
  rw [a, rowValue, state_one]
  decide

theorem recurrence (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 5 * a (n - 1) - 4 * a (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [a_ge _ (by omega), a_ge _ (by omega), a_ge _ (by omega)]
  rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega]
  have h1 : 1 ≤ 2 ^ (2 * (k + 4) + 1) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (2 * (k + 3) + 1) := Nat.one_le_two_pow
  have h3 : 1 ≤ 2 ^ (2 * (k + 2) + 1) := Nat.one_le_two_pow
  push_cast [h1, h2, h3]
  ring

theorem gf_mul : A * ((1 - X) * (1 - 4 * X)) = 1 - 2 * X + 20 * X ^ 2 - 16 * X ^ 3 := by
  have r (k : ℕ) : (a (k + 4) : ℚ) = 5 * a (k + 3) - 4 * a (k + 2) := by
    have h := recurrence (k + 4) (by omega)
    simp at h
    exact_mod_cast h
  have e2 : a 2 = 31 := by rw [a_ge 2 le_rfl]; norm_num
  have e3 : a 3 = 127 := by rw [a_ge 3 (by norm_num)]; norm_num
  simp only [A]
  ring_nf
  ext n
  rcases n with _ | _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, coeff_succ_mul_X, coeff_X_pow_mul', coeff_succ_X_mul, coeff_C_mul, r, a0, a1, e2, e3] <;> ring

theorem proof : Conjecture := by
  refine ⟨recurrence, ?_, fun n hn => a_ge n hn⟩
  have h0 : constantCoeff ((1 - X) * (1 - 4 * X) : ℚ⟦X⟧) ≠ 0 := by simp
  rw [← gf_mul, mul_assoc, PowerSeries.mul_inv_cancel _ h0, mul_one]

end OMA.S_oeis_a267941

theorem OMA.solution : type_of% @OMA.S_oeis_a267941.main :=
  ⟨OMA.S_oeis_a267941.proof.1, OMA.S_oeis_a267941.proof.2.1⟩
