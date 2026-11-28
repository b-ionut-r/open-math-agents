import OMAStatements.S_oeis_a126360

namespace OMA.S_oeis_a126360

open Finset Matrix PowerSeries

lemma cube_ones : adjacency *ᵥ (adjacency *ᵥ (adjacency *ᵥ ones)) =
    (4 : ℤ) • (adjacency *ᵥ (adjacency *ᵥ ones)) - (3 : ℤ) • (adjacency *ᵥ ones) - ones := by
  decide

lemma pow_step (n : ℕ) : adjacency ^ (n + 3) *ᵥ ones =
    (4 : ℤ) • (adjacency ^ (n + 2) *ᵥ ones) - (3 : ℤ) • (adjacency ^ (n + 1) *ᵥ ones) -
      adjacency ^ n *ᵥ ones := by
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
  rw [e3, e2, e1, cube_ones, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_smul]

lemma a_rec (m : ℕ) : a (m + 4) = 4 * a (m + 3) - 3 * a (m + 2) - a (m + 1) := by
  simp only [a]
  rw [pow_step m]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]

lemma a0 : a 0 = 1 := rfl
lemma a1 : a 1 = 6 := by decide
lemma a2 : a 2 = 16 := by decide
lemma a3 : a 3 = 44 := by decide

theorem solution_main :
    (∀ n : ℕ, 3 < n → a n = 4 * a (n - 1) - 3 * a (n - 2) - a (n - 3)) ∧
      denominator * generating = numerator := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega]
    exact a_rec m
  · simp only [denominator, numerator, generating, map_ofNat]
    ring_nf
    ext n
    rcases n with _ | _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X,
      ← map_ofNat C, coeff_mul_C, coeff_X_pow_mul', -eq_intCast, a_rec, a0, a1, a2, a3] <;> ring

end OMA.S_oeis_a126360

theorem OMA.solution : type_of% @OMA.S_oeis_a126360.main := OMA.S_oeis_a126360.solution_main
