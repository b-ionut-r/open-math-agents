import OMAStatements.S_oeis_a306948

section Proof

open PowerSeries OMA.S_oeis_a306948

private lemma egf_ode :
    d⁄dX ℚ egf + d⁄dX ℚ egf * X - C 2 * egf - egf * X = exp ℚ + exp ℚ * X := by
  have h : (1 + X) * d⁄dX ℚ (log ℚ) = 1 := by
    ext n; rcases n with _ | n <;> simp [deriv_log, add_mul, pow_succ]
  simp only [egf, Derivation.leibniz, derivative_exp, smul_eq_mul, map_add, derivative_X,
    derivative_one, map_ofNat]
  linear_combination (1 + X) * exp ℚ * h

private lemma rec1 (m : ℕ) :
    a (m + 2) + ((m : ℚ) - 1) * a (m + 1) - ((m : ℚ) + 1) * a m = (m : ℚ) + 2 := by
  have h := congrArg (coeff (m + 1)) egf_ode
  simp [coeff_derivative, coeff_exp] at h
  simp only [a, Nat.factorial_succ]
  push_cast [Nat.factorial_succ] at h ⊢
  linear_combination (norm := (field_simp; ring)) ((m : ℚ) + 1) * m.factorial * h

end Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a306948.main := by
  intro n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hr0 := rec1 r
  have hr1 := rec1 (r + 1)
  have hr2 := rec1 (r + 2)
  push_cast at hr0 hr1 hr2 ⊢
  linear_combination hr2 - 2 * hr1 + hr0
