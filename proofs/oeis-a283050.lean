import OMAStatements.S_oeis_a283050
import Mathlib

/-!
# Proof of OEIS A283050 conjecture

Credit: @AkiRA-COM-FP
-/

open OMA.S_oeis_a283050 in
theorem OMA.solution : type_of% @OMA.S_oeis_a283050.main := by
  classical
  have t (m : ℕ) : IsTerm (4 * (m + 1)) :=
    ⟨by omega, by rw [(Nat.minFac_eq_two_iff _).2 (by omega)]; omega⟩
  have hm : StrictMono a := Nat.nth_strictMono (Set.infinite_of_forall_exists_gt fun m => ⟨_, t m, by omega⟩)
  intro n
  have h : a (Nat.count IsTerm _) = _ := Nat.nth_count (t (a n / 4))
  have : a (n + 1) ≤ _ := hm.monotone (hm.lt_iff_lt.1 (by rw [h]; omega : a n < a (Nat.count IsTerm _)))
  have := hm (Nat.lt_add_one n)
  omega
