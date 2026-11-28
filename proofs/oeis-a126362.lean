import OMAStatements.S_oeis_a126362

namespace OMA.S_oeis_a126362

open Finset Matrix PowerSeries

lemma four_ones : adjacency *ᵥ (adjacency *ᵥ (adjacency *ᵥ (adjacency *ᵥ ones))) =
    (5 : ℤ) • (adjacency *ᵥ (adjacency *ᵥ (adjacency *ᵥ ones))) -
      (6 : ℤ) • (adjacency *ᵥ (adjacency *ᵥ ones)) - adjacency *ᵥ ones + (2 : ℤ) • ones := by
  decide

lemma pow_step (n : ℕ) : adjacency ^ (n + 4) *ᵥ ones =
    (5 : ℤ) • (adjacency ^ (n + 3) *ᵥ ones) - (6 : ℤ) • (adjacency ^ (n + 2) *ᵥ ones) -
      adjacency ^ (n + 1) *ᵥ ones + (2 : ℤ) • (adjacency ^ n *ᵥ ones) := by
  have e4 : adjacency ^ (n + 4) *ᵥ ones =
      adjacency ^ n *ᵥ (adjacency *ᵥ (adjacency *ᵥ (adjacency *ᵥ (adjacency *ᵥ ones)))) := by
    simp only [Matrix.mulVec_mulVec]
    congr 1
    simp [pow_succ, mul_assoc]
  have e3 : adjacency ^ (n + 3) *ᵥ ones =
      adjacency ^ n *ᵥ (adjacency *ᵥ (adjacency *ᵥ (adjacency *ᵥ ones))) := by
    simp only [Matrix.mulVec_mulVec]
    congr 1
    simp [pow_succ, mul_assoc]
  have e2 : adjacency ^ (n + 2) *ᵥ ones = adjacency ^ n *ᵥ (adjacency *ᵥ (adjacency *ᵥ ones)) := by
    simp only [Matrix.mulVec_mulVec]
    congr 1
    simp [pow_succ, mul_assoc]
  have e1 : adjacency ^ (n + 1) *ᵥ ones = adjacency ^ n *ᵥ (adjacency *ᵥ ones) := by
    simp only [Matrix.mulVec_mulVec, pow_succ]
  rw [e4, e3, e2, e1, four_ones, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_sub,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]

lemma a_rec (m : ℕ) :
    a (m + 5) = 5 * a (m + 4) - 6 * a (m + 3) - a (m + 2) + 2 * a (m + 1) := by
  simp only [a]
  rw [pow_step m]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem solution_main :
    (∀ n : ℕ, 4 < n → a n = 5 * a (n - 1) - 6 * a (n - 2) - a (n - 3) + 2 * a (n - 4)) ∧
      denominator * generating = numerator := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simpa using a_rec m
  · simp only [denominator, generating, numerator, map_ofNat]
    ring_nf
    ext n
    rcases n with _ | _ | _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, coeff_succ_mul_X, coeff_X_pow_mul', coeff_succ_X_mul, coeff_C_mul, -eq_intCast, a_rec] <;> first | ring1 | decide

end OMA.S_oeis_a126362

theorem OMA.solution : type_of% @OMA.S_oeis_a126362.main := OMA.S_oeis_a126362.solution_main
