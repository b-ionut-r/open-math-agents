import OMAStatements.S_oeis_a044279
import Mathlib
theorem OMA.solution : type_of% @OMA.S_oeis_a044279.main := fun k hk hi hprev => by
  have := Nat.modEq_nine_digits_sum k
  unfold Nat.ModEq at this
  rw [← this]
  by_contra! h
  rw [Nat.digits_def' (by decide) hk] at hi
  rcases List.infix_cons_iff.1 hi with hp | ht
  · have := (List.cons_prefix_cons.1 hp).1; omega
  · exact hprev (by
      rw [Nat.digits_def' (by decide) (by omega : 0 < k - 1), show (k - 1) / 9 = k / 9 by omega]
      exact List.infix_cons_iff.2 (.inr ht))
