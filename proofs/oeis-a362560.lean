import OMAStatements.S_oeis_a362560
import Mathlib

-- Problem: A362560: Number of integer partitions of n whose weighted sum is not divisible by n.
-- Upstream: formal-conjectures statements/oeis-a362560.lean:0 (declaration OMA.S_oeis_a362560.main)
-- Credit: @rorcores (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Proof.  Let y = (y_1, ..., y_k) have sum n.  The weighted sum of y is the sum of i * y_i and the
-- weighted sum of the reverse is the sum of (k + 1 - i) * y_i, so the two weighted sums add up to
-- (k + 1) * n, a multiple of n.  Hence n divides one of them if and only if it divides the other.
--
-- In Lean the identity  W(y) + W(reverse y) = (k + 1) * sum(y)  is proved by induction on the list,
-- through the auxiliary recursive function wFrom c y = c * y_1 + (c + 1) * y_2 + ...

open OMA.S_oeis_a362560 in
theorem OMA.solution : type_of% @OMA.S_oeis_a362560.main := by
  have hc (a : ℕ) (l : List ℕ) : weightedSum (a :: l) = a + weightedSum l + l.sum := by
    simp [weightedSum, Fin.sum_univ_succ, add_mul, Finset.sum_add_distrib, Fin.sum_univ_getElem]
    ring
  have ha (a : ℕ) (l : List ℕ) : weightedSum (l ++ [a]) = weightedSum l + (l.length + 1) * a := by
    induction l with
    | nil => simp [weightedSum]
    | cons b l ih => simp only [List.cons_append, hc, ih, List.sum_append]; simp; ring
  have key (l : List ℕ) : weightedSum l + weightedSum l.reverse = (l.length + 1) * l.sum := by
    induction l with
    | nil => simp [weightedSum]
    | cons a l ih => simp only [List.reverse_cons, ha, hc, List.length_reverse]; simp; linarith
  rintro n y - ⟨-, -, rfl⟩
  have hd : y.sum ∣ weightedSum y + weightedSum y.reverse := by rw [key]; exact dvd_mul_left _ _
  exact ⟨fun h => (Nat.dvd_add_right h).1 hd, fun h => (Nat.dvd_add_left h).1 hd⟩
