import OMAStatements.S_oeis_a026002
open OMA.S_oeis_a026002

theorem OMA.solution : type_of% @OMA.S_oeis_a026002.main := fun n hn => by
  have z (i : ℕ) : D i 0 = 1 := by cases i <;> simp [D]
  have s (i j : ℕ) : D (i + 1) (j + 1) = D i (j + 1) + D i j + D (i + 1) j := by simp [D]
  have one (i : ℕ) : D i 1 = 2 * i + 1 := by
    induction i with | zero => simp [D] | succ i ih => rw [s, ih, z, z]; ring
  have two (i : ℕ) : D i 2 = 2 * i * i + 2 * i + 1 := by
    induction i with | zero => simp [D] | succ i ih => rw [s, ih, one, one]; ring
  have sy (i : ℕ) : ∀ j, D i j = D j i := by
    induction i with
    | zero => intro j; rw [z]; cases j <;> simp [D]
    | succ i ih =>
      intro j
      induction j with
      | zero => rw [z]; simp [D]
      | succ j ihj => rw [s, s, ih, ih, ihj]; ring
  have k (i : ℕ) : ∀ j, 2 * mm i j = D i (j + 2) + D (i + 2) j := by
    induction i with
    | zero => intro j; cases j with | zero => simp [D, mm] | succ j => simp only [mm]; rw [sy 2, two]; simp [D]; ring
    | succ i ih =>
      intro j
      induction j with
      | zero => simp only [mm]; rw [two, z]; ring
      | succ j ihj =>
        simp only [mm]
        rw [show D (i + 1) (j + 1 + 2) = D i (j + 3) + D i (j + 2) + D (i + 1) (j + 2) from s i (j + 2),
          show D (i + 1 + 2) (j + 1) = D (i + 2) (j + 1) + D (i + 2) j + D (i + 3) j from s (i + 2) j]
        linear_combination ihj + ih j + ih (j + 1)
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := k n n
  rw [sy (n + 2)] at this
  show mm n n = D n (n + 2)
  omega
