import OMAStatements.S_oeis_a355175
import Mathlib

namespace A355175Proof
open OMA.S_oeis_a355175

def U (n : ℕ) : Matrix (Fin n) (Fin 3) ℚ :=
  fun i b => ![(i.val : ℚ)^2, -2 * (i.val : ℚ), 1] b

def V (n : ℕ) : Matrix (Fin 3) (Fin n) ℚ :=
  fun c j => ![1, (j.val : ℚ), (j.val : ℚ)^2] c

lemma decomp' (n : ℕ) : quadraticToeplitz n = 1 + U n * V n := by
  ext i j
  simp only [quadraticToeplitz, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
    Fin.sum_univ_three, U, V]
  simp
  ring

lemma sums (n : ℕ) : ∑ j ∈ Finset.range n, (j : ℚ) = n * (n - 1) / 2 ∧
    ∑ j ∈ Finset.range n, (j : ℚ) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 ∧
    ∑ j ∈ Finset.range n, (j : ℚ) ^ 3 = n ^ 2 * (n - 1) ^ 2 / 4 ∧
    ∑ j ∈ Finset.range n, (j : ℚ) ^ 4 = n * (n - 1) * (2 * n - 1) * (3 * n ^ 2 - 3 * n - 1) / 30 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ, ih]
    push_cast
    refine ⟨by ring, by ring, by ring, by ring⟩

end A355175Proof

open OMA.S_oeis_a355175 A355175Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a355175.main := by
  intro n
  unfold a
  rw [decomp', Matrix.det_one_add_mul_comm, Matrix.det_fin_three]
  obtain ⟨h1, h2, h3, h4⟩ := sums n
  simp [Matrix.mul_apply, U, V]
  ring_nf
  simp only [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => (j : ℚ) ^ 2),
    Fin.sum_univ_eq_sum_range (fun j => (j : ℚ) ^ 3), Fin.sum_univ_eq_sum_range (fun j => (j : ℚ) ^ 4),
    Fin.sum_univ_eq_sum_range (fun j => (j : ℚ)), h1, h2, h3, h4]
  ring
