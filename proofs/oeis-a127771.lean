import OMAStatements.S_oeis_a127771
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a127771.main := by
  intro N i j
  let U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ := fun i j => if (j : ℕ) ≤ i ∧ (i : ℕ) ≤ 2 * j then 1 else 0
  let f := Int.castRingHom ℚ
  have hU : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by
    rw [Matrix.det_of_isLowerTriangular _ fun i j h => if_neg (by have : (i : ℕ) < j := h; omega)]
    simp; intro a; simp [show (a : ℕ) ≤ 2 * a by omega])
  have hA : OMA.S_oeis_a127771.A N = Matrix.diagonal (fun i : Fin (N + 1) => 1 / (((i : ℕ) + 1).totient : ℚ)) * U.map f := by
    ext; rw [Matrix.diagonal_mul, Matrix.map_apply]; simp [OMA.S_oeis_a127771.A, U, f]
  rw [Matrix.inv_eq_right_inv (B := U⁻¹.map f * Matrix.diagonal fun k : Fin (N + 1) => (((k : ℕ) + 1).totient : ℚ))]
  · exact ⟨U⁻¹ i j * ((j : ℕ) + 1).totient, by simp [Matrix.mul_diagonal, f]⟩
  rw [hA, Matrix.mul_assoc, ← Matrix.mul_assoc (U.map f), ← Matrix.map_mul, hU, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr; ext k
  have : (((k : ℕ) + 1).totient : ℚ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (Nat.succ_pos _)).ne'
  field_simp
