import OMAStatements.S_oeis_a203233
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

namespace OpenMath.A203233

open OMA.S_oeis_a203233

private theorem step (n : ℕ) :
    products (n+1) = ((products n).1 * digit n,
      (products n).2 * digit n + (products n).1) := by
  change (let (p,e) := products n; (p * digit n, e * digit n + p)) = _
  cases products n; rfl

private theorem block (n : ℕ) :
    products (n+2) = (6 * (products n).1,
      6 * (products n).2 + 5 * (products n).1) := by
  rw [step (n+1), step n]
  simp only [digit]
  have h1 : (n+1) % 2 = (n % 2 + 1) % 2 := by omega
  rw [h1]
  have hr : n % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize n % 2 = r at hr ⊢
  interval_cases r <;> apply Prod.ext <;> norm_num <;> ring

private theorem shift_recur (n : ℕ) :
    a (n+4) = 12 * a (n+2) - 36 * a n := by
  unfold a
  rw [show n+4 = (n+2)+2 by omega, block (n+2), block n]
  dsimp
  ring

open PowerSeries

theorem main :
    (∀ n : ℕ, 4 < n → a n = 12 * a (n-2) - 36 * a (n-4)) ∧
    ((1 - C 6 * X^2 : ℤ⟦X⟧)^2 * mk a = X^1 + C 5 * X^2 + C 9 * X^3) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k+4 := ⟨n-4, by omega⟩
    simp [shift_recur]
  · simp only [map_ofNat]
    ring_nf
    ext n
    rcases n with _ | _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, coeff_succ_mul_X, coeff_X_pow_mul', coeff_succ_X_mul, coeff_C_mul, -eq_intCast, shift_recur] <;> first | ring1 | decide

end OpenMath.A203233

theorem OMA.solution : type_of% @OMA.S_oeis_a203233.main := OpenMath.A203233.main
