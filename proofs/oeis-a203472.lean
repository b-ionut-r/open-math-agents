import OMAStatements.S_oeis_a203472
import Mathlib.Data.Nat.Factorial.BigOperators
open OMA.S_oeis_a203472 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a203472.main := fun n hn => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.superFactorial_succ, Nat.mul_comm, a, show m + 1 + 1 + 2 = m + 3 + 1 from rfl, prod_Icc_succ_top (by omega)]
    refine Nat.mul_dvd_mul ih ?_
    convert Nat.factorial_dvd_ascFactorial (m + 7) (m + 1) using 1
    rw [prod_Ico_eq_prod_range, Nat.ascFactorial_eq_prod_range, show m + 3 + 1 - 3 = m + 1 from rfl]
    exact prod_congr rfl fun k _ => by omega
