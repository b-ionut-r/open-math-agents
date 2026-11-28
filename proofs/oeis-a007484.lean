import OMAStatements.S_oeis_a007484

open OMA.S_oeis_a007484 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007484.main := by
  intro n
  induction n using Nat.twoStepInduction with
  | more n h1 h2 => simp only [a, b, c] at *; omega
  | _ => rfl
