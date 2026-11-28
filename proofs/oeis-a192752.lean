import OMAStatements.S_oeis_a192752

namespace OMA.P192752

open Polynomial OMA.S_oeis_a192752

/-- Coordinates of the reduction of `p n` in the basis `1, x`. -/
def w : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => ((w n).2 + (4 * ((n : ℤ) + 1) + 3), (w n).1 + (w n).2)

lemma red (n : ℕ) : ∃ s : ℤ[X],
    p n = (X ^ 2 - X - 1) * s + (C (w n).2 * X + C (w n).1) := by
  induction n with
  | zero => exact ⟨0, by simp [w, p]⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨X * s + C (w n).2, ?_⟩
    rw [p, hs]
    simp only [w, map_add]
    ring

lemma q_monic : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!

lemma q_degree : (X ^ 2 - X - 1 : ℤ[X]).degree = 2 := by compute_degree!

lemma rem (n : ℕ) : p n %ₘ (X ^ 2 - X - 1) = C (w n).2 * X + C (w n).1 := by
  obtain ⟨s, hs⟩ := red n
  refine (div_modByMonic_unique s _ q_monic ⟨?_, ?_⟩).2
  · rw [hs]; ring
  · rw [q_degree]
    exact lt_of_le_of_lt (degree_linear_le) (by norm_num)

lemma a_eq (n : ℕ) : a n = (w n).1 := by
  unfold a
  rw [rem]; simp

lemma key : ∀ n : ℕ, (w n).1 = (Nat.fib (n + 3) : ℤ) + 5 * (Nat.fib (n + 2) : ℤ) - 2 * (Nat.fib (n + 1) : ℤ) - 4 ∧
    (w n).2 = (Nat.fib (n + 4) : ℤ) + 5 * (Nat.fib (n + 3) : ℤ) - 2 * (Nat.fib (n + 2) : ℤ) - 4 * (n : ℤ) - 11 := by
  intro n
  induction n with
  | zero => simp [w, Nat.fib_add_two]
  | succ n ih =>
    simp only [w, ih.1, ih.2, Nat.fib_add_two]
    push_cast
    constructor <;> ring
end OMA.P192752

open OMA.S_oeis_a192752 OMA.P192752 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192752.main := by
  intro n
  rw [a_eq, (key n).1]
  ring
