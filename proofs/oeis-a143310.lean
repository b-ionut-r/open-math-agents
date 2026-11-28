import OMAStatements.S_oeis_a143310

open OMA.S_oeis_a143310 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143310.main := by
  intro n k hk _
  refine (Finset.sum_bij_ne_zero (fun i _ _ => i * k) (fun a ha h => ?_)
    (fun a _ _ b _ _ h => Nat.eq_of_mul_eq_mul_right hk h) (fun b hb h => ?_) (fun a ha h => ?_)).symm
  all_goals simp_all [A000012, A127446]
  · nlinarith
  · obtain ⟨-, ⟨m, rfl⟩, -⟩ := h
    exact ⟨m, ⟨by nlinarith, by rintro rfl; simp at hb, by omega⟩, ⟨by nlinarith, by nlinarith⟩, mul_comm _ _⟩
  · nlinarith
