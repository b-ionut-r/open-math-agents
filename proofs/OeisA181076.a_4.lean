import FormalConjectures.OEIS.«181076»

open PowerSeries OeisA181076 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OeisA181076.a_4 := by
  have h0 (f) : constantCoeff (hannaLog f) = 0 := by simp [hannaLog, ← coeff_zero_eq_constantCoeff_apply]
  unfold a hannaExp
  rw [coeff_subst' (.of_constantCoeff_zero' (h0 _)),
    finsum_eq_sum_of_support_subset (s := Finset.range 5)]
  · norm_num [Finset.sum_range_succ, coeff_exp, pow_succ, coeff_mul,
      Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      hannaLog, coeff_mk, Finset.sum_Icc_succ_top, Nat.factorial]
  intro d hd
  by_contra h
  exact hd (by dsimp only; rw [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 (h0 _)) d) 4 (by simp at h; omega),
    smul_zero])
