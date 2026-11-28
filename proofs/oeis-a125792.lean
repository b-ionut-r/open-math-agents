import OMAStatements.S_oeis_a125792
open OMA.S_oeis_a125792 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a125792.main := fun n _ => by
  have s (n k : ℕ) : T (n + 1) k = ∑ j ∈ range (k + 1), T n (2 * j) := by
    induction k with
    | zero => cases n <;> simp [T]
    | succ k ih => rw [sum_range_succ, ← ih, T]
  have t (n : ℕ) : ∀ k, T (n + 1) (2 * k) = N n (2 * k + 1) := by
    induction n with
    | zero => intro k; simp [s, T, N]
    | succ n ih =>
      intro k
      rw [s, N]
      exact sum_nbij' (· + 1) (· - 1) (fun a h => by simp only [mem_range, mem_Icc] at h ⊢; omega)
        (fun a h => by simp only [mem_range, mem_Icc] at h ⊢; omega) (fun a h => by simp)
        (fun a h => by simp only [mem_Icc] at h ⊢; omega)
        fun j _ => by rw [ih, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  exact t n 1
