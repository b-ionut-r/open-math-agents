import FormalConjectures.OEIS.«181076»

namespace OMA.A181076_a3

open PowerSeries OeisA181076

noncomputable abbrev L : ℚ⟦X⟧ := hannaLog fun n k => ((n + k - 1).choose k : ℤ) ^ n

lemma L0 : coeff 0 L = 0 := by
  simp [L, hannaLog, coeff_mk]

lemma L1 : coeff 1 L = 1 := by
  simp [L, hannaLog, coeff_mk]

lemma L2 : coeff 2 L = 3 / 2 := by
  simp [L, hannaLog, coeff_mk, Finset.sum_Icc_succ_top]
  norm_num

lemma L3 : coeff 3 L = 10 / 3 := by
  simp [L, hannaLog, coeff_mk, Finset.sum_Icc_succ_top]
  norm_num

lemma hX : (X : ℚ⟦X⟧) ∣ L := by
  rw [X_dvd_iff]
  simpa using L0

lemma low (d k : ℕ) (hd : k < d) : coeff k (L ^ d) = 0 := by
  have h : (X : ℚ⟦X⟧) ^ d ∣ L ^ d := pow_dvd_pow_of_dvd hX d
  rw [X_pow_dvd_iff] at h
  exact h k hd

end OMA.A181076_a3

open PowerSeries OMA.A181076_a3 in
theorem OMA.solution : type_of% @OeisA181076.a_3 := by
  have hs : HasSubst L := HasSubst.of_constantCoeff_zero' (by simpa using L0)
  show coeff 3 (subst L (exp ℚ)) = 5
  rw [coeff_subst' hs]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (3 + 1))]
  · simp [Finset.sum_range_succ, coeff_exp, pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, L0, L1, L2, L3, coeff_one]
    norm_num
  · intro d hd
    simp only [Function.mem_support] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hd (by rw [low d 3 (by omega), smul_zero])
