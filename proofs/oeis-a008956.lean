import OMAStatements.S_oeis_a008956
open Finset OMA.S_oeis_a008956

theorem OMA.solution : type_of% @OMA.S_oeis_a008956.main := fun n => by
  have z (n : ℕ) : ∀ k, n < k → entry n k = 0 := by
    induction n with
    | zero => rintro (_ | k) h <;> first | omega | rfl
    | succ n ih =>
      rintro (_ | k) h
      · omega
      simp [entry, ih k (by omega), ih (k + 1) (by omega)]
  unfold absOddCoefficient
  induction n with
  | zero => simp [entry]
  | succ n ih =>
    have h := sum_range_succ' (entry n) (n + 1)
    rw [sum_range_succ, z n (n + 1) (by omega)] at h
    have : entry n 0 = 1 := by cases n <;> rfl
    rw [prod_range_succ, ← ih, sum_range_succ']
    simp only [entry, sum_add_distrib, ← mul_sum]
    linarith
