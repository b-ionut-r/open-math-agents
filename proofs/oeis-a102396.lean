import OMAStatements.S_oeis_a102396
open OMA.S_oeis_a102396

theorem OMA.solution : type_of% @OMA.S_oeis_a102396.main := fun n => ⟨weight n, by
  have hJ (k : ℕ) : J (k + 1) = 2 * J k + 1 - 2 * ((k % 2 : ℕ) : ℤ) := by
    induction k with
    | zero => rfl
    | succ k ih => show J (k + 2) = _; rw [J, ih]; omega
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    rw [a, Nat.binaryRec_eq b n (Or.inl rfl)]
    conv_rhs => rw [weight, Nat.binaryRec_eq b n (Or.inl rfl)]
    cases b
    · exact ih
    · show 2 * a n + 1 - 2 * ((weight n % 2 : ℕ) : ℤ) = J (weight n + 1)
      rw [ih, hJ]⟩
