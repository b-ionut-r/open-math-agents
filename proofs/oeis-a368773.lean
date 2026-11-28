import OMAStatements.S_oeis_a368773
import Mathlib

namespace OMA.A368773Proof

open PowerSeries OMA.S_oeis_a368773

lemma hasSubst : HasSubst (-10 * X ^ 2 + 9 * X ^ 4 : PowerSeries ℚ) :=
  HasSubst.of_constantCoeff_zero' (by simp)

lemma radical_sq : radical ^ 2 = 1 - 10 * X ^ 2 + 9 * X ^ 4 := by
  have h : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add]
    have : (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
    rw [this, PowerSeries.binomialSeries_nat, pow_one]
  unfold radical
  rw [← subst_pow hasSubst, h, ← coe_substAlgHom hasSubst, map_add, map_one,
    coe_substAlgHom hasSubst, subst_X hasSubst]
  ring

lemma ode_R : 2 * (1 - 10 * X ^ 2 + 9 * X ^ 4) * derivative ℚ radical =
    radical * (-20 * X + 36 * X ^ 3) := by
  have hsq := radical_sq
  have hD : derivative ℚ (radical ^ 2) = derivative ℚ (1 - 10 * X ^ 2 + 9 * X ^ 4 : ℚ⟦X⟧) :=
    congrArg _ hsq
  have hP : derivative ℚ (1 - 10 * X ^ 2 + 9 * X ^ 4 : PowerSeries ℚ) = -20 * X + 36 * X ^ 3 := by
    simp [← map_ofNat C]
    simp only [map_ofNat]
    ring
  rw [hP, sq, Derivation.leibniz, smul_eq_mul] at hD
  linear_combination (-2 * derivative ℚ radical) * hsq + radical * hD

lemma ode_B : 2 * (1 - 10 * X ^ 2 + 9 * X ^ 4) * derivative ℚ B =
    (6 - 2 * X - 6 * X ^ 2 + 18 * X ^ 3) * B := by
  have hU : (1 - 3 * X : ℚ⟦X⟧) * (1 - 3 * X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hDU : derivative ℚ ((1 - 3 * X : ℚ⟦X⟧)⁻¹) = 3 * ((1 - 3 * X : ℚ⟦X⟧)⁻¹) ^ 2 := by
    rw [derivative_inv']
    simp [← map_ofNat C]
    ring
  have h1 := ode_R
  unfold B
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDU]
  linear_combination ((1 - 3 * X : ℚ⟦X⟧)⁻¹) * h1 +
    (6 * radical * (1 - 3 * X : ℚ⟦X⟧)⁻¹ * (1 - X ^ 2) * (1 + 3 * X)) * hU

end OMA.A368773Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a368773.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have h := congrArg (PowerSeries.coeff (k + 4)) OMA.A368773Proof.ode_B
  simp [← map_ofNat PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_derivative, mul_add, add_mul, sub_mul, mul_sub, mul_assoc] at h
  rcases k with _ | k <;> simp [OMA.S_oeis_a368773.a, PowerSeries.coeff_X] <;>
    push_cast at h ⊢ <;> linear_combination h / 8
