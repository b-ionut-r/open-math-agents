import OMAStatements.S_oeis_a192942

namespace OMA.P192942

open Polynomial OMA.S_oeis_a192942

/-- Coordinates of the reduction of `p n` in the basis `1, x`. -/
def w : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (((n : ℤ) + 1) * (w n).1 + 2 * (w n).2, 2 * (w n).1 + (((n : ℤ) + 1) + 2) * (w n).2)

lemma p_succ (n : ℕ) : p (n + 1) = p n * (C 2 * X + C ((n : ℤ) + 1)) := by
  unfold p
  rw [Finset.prod_Icc_succ_top (by omega)]
  push_cast
  rfl

lemma red (n : ℕ) : ∃ s : ℤ[X],
    p n = (X ^ 2 - X - 1) * s + (C (w n).2 * X + C (w n).1) := by
  induction n with
  | zero => exact ⟨0, by simp [w, p]⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s * (C 2 * X + C ((n : ℤ) + 1)) + C (2 * (w n).2), ?_⟩
    rw [p_succ, hs]
    simp only [w, map_add, map_mul, map_one, map_ofNat]
    ring

lemma q_monic : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!

lemma q_degree : (X ^ 2 - X - 1 : ℤ[X]).degree = 2 := by compute_degree!

lemma rem (n : ℕ) : p n %ₘ (X ^ 2 - X - 1) = C (w n).2 * X + C (w n).1 := by
  obtain ⟨s, hs⟩ := red n
  refine (div_modByMonic_unique s _ q_monic ⟨?_, ?_⟩).2
  · rw [hs]; ring
  · rw [q_degree]
    exact lt_of_le_of_lt (degree_linear_le) (by norm_num)

lemma a_eq (n : ℕ) : a n = (w n).2 := by
  unfold a
  rw [rem, coeff_add, coeff_C_mul, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, mul_one, add_zero]

end OMA.P192942

open OMA.S_oeis_a192942 OMA.P192942 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192942.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp [a_eq, w]
  ring
