import OMAStatements.S_oeis_a131439
import Mathlib
open OMA.S_oeis_a131439
theorem OMA.solution : type_of% @OMA.S_oeis_a131439.main := by
  have e (n) : sequence n = (fwdDiff 1)^[n] input 0 := by
    rw [fwdDiff_iter_eq_sum_shift]; exact Finset.sum_congr rfl fun k _ => by simp
  have i (m) : (fwdDiff 1)^[m + 2] input = fun k : ℕ => ((k : ℤ) + 7 + 2 * m) * 2 ^ (k + 1) := by
    induction m with
    | zero => funext k; simp [fwdDiff, input]; ring
    | succ m ih => rw [Function.iterate_succ_apply', ih]; funext k; simp [fwdDiff]; ring
  exact ⟨by decide, by decide, fun k => by rw [e, i]; simp; ring⟩
