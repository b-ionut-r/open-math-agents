import OMAStatements.S_oeis_a144751
open OMA.S_oeis_a144751
def f : ℕ → ℕ | 0 => 3 | n + 1 => 1 + f n + (f n).minFac
theorem L (n) : b n = f n ∧ Odd (f n) := by
  induction n with
  | zero => exact ⟨rfl, by decide⟩
  | succ n ih =>
    have := Odd.of_dvd_nat ih.2 (Nat.minFac_dvd _)
    refine ⟨by simp [b, f, lopf, ih.1, Nat.factorization_eq_zero_of_not_dvd ih.2.not_two_dvd_nat], ?_⟩
    rw [Nat.odd_iff] at *; simp only [f]; omega
theorem OMA.solution : type_of% @OMA.S_oeis_a144751.main := fun h => by
  have := h 43 (by decide)
  rw [show a 43 = f 42 from (L _).1, show a 37 = f 36 from (L _).1, show a 31 = f 30 from (L _).1] at this
  revert this; decide +kernel
