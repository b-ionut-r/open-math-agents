import OMAStatements.S_oeis_a081071
open OMA.S_oeis_a081071 Nat Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a081071.main := fun n hn => by
  have L (m : ℕ) : lucas (m + 1) = fib m + fib (m + 2) ∧ lucas (m + 2) = fib (m + 1) + fib (m + 3) := by
    induction m with
    | zero => simp [lucas, fib_add_two]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      show lucas (m + 2) + lucas (m + 1) = _
      rw [ih.1, ih.2]
      simp only [fib_add_two]
      ring
  have E (m : ℕ) : ∑ k ∈ range (m + 1), fib (2 * k) + 1 = fib (2 * m + 1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, add_right_comm, ih, show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, fib_add_two]; rfl
  have e := E (2 * n)
  rw [show 2 * (2 * n) + 1 = 4 * n + 1 by ring, ← sum_range_add_sum_Ico _ (show 2 ≤ 2 * n + 1 by omega),
    Ico_add_one_right_eq_Icc, show ∑ k ∈ range 2, fib (2 * k) = 1 by decide] at e
  have : lucas (4 * n + 2) = fib (4 * n + 1) + fib (4 * n + 3) := (L _).1
  rw [a]
  omega
