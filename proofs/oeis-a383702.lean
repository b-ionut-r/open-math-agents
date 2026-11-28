import OMAStatements.S_oeis_a383702
import Mathlib

-- Problem: A383702, the conjectured recurrence for the x^2-coefficients of prod (x + 4j + 3).
-- Upstream: formal-conjectures statements/oeis-a383702.lean (declaration OMA.S_oeis_a383702.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- Proof: multiplying by (x + c) gives w(n+1) = v(n) + c w(n), v(n+1) = u(n) + c v(n),
-- u(n+1) = c u(n) for the coefficients of x^2, x, 1; eliminating u and v gives the recurrence
-- (E - c(n+2))(E - c(n+1))(E - c(n)) w = 0, which expands to the stated one.

open Polynomial OMA.S_oeis_a383702 in
theorem OMA.solution : type_of% @OMA.S_oeis_a383702.main := by
  rintro (_ | _ | _ | m) hn
  iterate 3 omega
  simp only [a, row, Finset.prod_range_succ, mul_add, coeff_add, coeff_mul_X, coeff_mul_C, coeff_mul_X_zero,
    Nat.add_sub_cancel, show m + 1 + 1 + 1 - 2 = m + 1 from rfl, show m + 1 + 1 + 1 - 3 = m from rfl]
  push_cast
  ring
