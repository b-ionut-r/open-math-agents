import OMAStatements.S_oeis_a299154
open OMA.S_oeis_a299154

theorem OMA.solution : type_of% @OMA.S_oeis_a299154.main := fun d hd => by
  have it (k m : ℕ) : ((fun j => (Nat.digits 10 j).sum)^[k] m ≡ m [MOD 9]) ∧
      (m < k + 10 → (fun j => (Nat.digits 10 j).sum)^[k] m < 10) := by
    induction k generalizing m with
    | zero => exact ⟨rfl, fun h => by simpa using h⟩
    | succ k ih =>
      refine ⟨(ih _).1.trans (Nat.modEq_nine_digits_sum m).symm, fun hm => (ih _).2 ?_⟩
      show (Nat.digits 10 m).sum < k + 10
      have := Nat.digit_sum_le 10 m
      rcases Nat.lt_or_ge m 10 with h | h
      · omega
      rw [Nat.digits_def' (by decide) (by omega), List.sum_cons]
      have := Nat.digit_sum_le 10 (m / 10)
      omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  refine (Nat.infinite_setOfPred_prime_and_modEq (by decide) (by
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide : d.Coprime 9)).mono fun p hp => ⟨hp.1, ?_⟩
  have : digitalRoot p < 10 := (it p p).2 (by omega)
  have : digitalRoot p % 9 = d % 9 := (it p p).1.trans hp.2
  omega
