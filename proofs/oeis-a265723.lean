import OMAStatements.S_oeis_a265723

-- The state of rule 1 repeats after two steps. Count its cells in each phase
-- and use the resulting recurrence to verify the power-series identity.
-- Proof by @anmolspace. The statement is due to @snoozingnewt.

namespace CellCountProof

open OMA.S_oeis_a265723
open PowerSeries

private theorem new_on (l c r : Bool) : ruleOut 1 l c r = true ↔
    l ≠ true ∧ c ≠ true ∧ r ≠ true := by
  cases l <;> cases c <;> cases r <;> decide

private theorem phases (k : ℕ) : (∀ i, cell 1 (2 * k) i = true ↔ i = 0) ∧
    (∀ i, cell 1 (2 * k + 1) i = true ↔ i < -1 ∨ 1 < i) := by
  have odd_phase (m : ℕ) (h : ∀ i, cell 1 (2 * m) i = true ↔ i = 0) :
      ∀ i, cell 1 (2 * m + 1) i = true ↔ i < -1 ∨ 1 < i := by
    intro i
    rw [cell, new_on]
    simp only [ne_eq, h]
    omega
  induction k with
  | zero =>
    have h : ∀ i, cell 1 (2 * 0) i = true ↔ i = 0 := by simp [cell]
    exact ⟨h, odd_phase 0 h⟩
  | succ k ih =>
    have h : ∀ i, cell 1 (2 * (k + 1)) i = true ↔ i = 0 := by
      intro i
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, cell, new_on]
      simp only [ne_eq, ih.2]
      omega
    exact ⟨h, odd_phase _ h⟩

private theorem even_count (k : ℕ) : a (2 * k) = 4 * (k : ℤ) := by
  let n := 2 * k
  change a n = _
  have val (j : ℕ) : (if cell 1 n ((j : ℤ) - n) then (0 : ℤ) else (1 : ℤ)) = 1 - (if j = n then (1 : ℤ) else 0) := by
    simp only [n, (phases k).1]
    split_ifs <;> omega
  have hn : n < 2 * n + 1 := by omega
  simp only [a, val]
  simp [Finset.sum_sub_distrib, hn]
  dsimp [n]
  ring

private theorem odd_count (k : ℕ) : a (2 * k + 1) = 3 := by
  let n := 2 * k + 1
  change a n = _
  have val (j : ℕ) : (if cell 1 n ((j : ℤ) - n) then (0 : ℤ) else (1 : ℤ)) = (if j = n - 1 then (1 : ℤ) else 0) + (if j = n then (1 : ℤ) else 0) + (if j = n + 1 then (1 : ℤ) else 0) := by
    simp only [n, (phases k).2]
    split_ifs <;> omega
  have h₁ : n - 1 < 2 * n + 1 := by omega
  have h₂ : n < 2 * n + 1 := by omega
  have h₃ : n + 1 < 2 * n + 1 := by dsimp [n]; omega
  simp only [a, val]
  simp [Finset.sum_add_distrib, h₁, h₂, h₃]

private theorem stride (n : ℕ) : a (n + 4) = 2 * a (n + 2) - a n := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 2 * k + 4 = 2 * (k + 2) by omega, show 2 * k + 2 = 2 * (k + 1) by omega,
      even_count, even_count, even_count]
    push_cast
    ring
  · rw [show 2 * k + 1 + 4 = 2 * (k + 2) + 1 by omega,
      show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega, odd_count, odd_count, odd_count]
    norm_num

private theorem recurrence (n : ℕ) (hn : 3 < n) : a n = 2 * a (n - 2) - a (n - 4) := by
  have h := stride (n - 4)
  rwa [show n - 4 + 4 = n by omega, show n - 4 + 2 = n - 2 by omega] at h

open scoped PowerSeries

private theorem generating : mk (fun n => (a n : ℚ)) * ((1 - X) ^ 2 * (1 + X) ^ 2) = X * (3 + 4 * X - 3 * X ^ 2) := by
  have r (k : ℕ) : (a (k + 4) : ℚ) = 2 * a (k + 2) - a k := by exact_mod_cast stride k
  ring_nf
  ext n
  rcases n with _ | _ | _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, coeff_succ_mul_X, coeff_X_pow_mul', coeff_succ_X_mul, coeff_C_mul, r, show a 0 = 0 by decide, show a 1 = 3 by decide, show a 2 = 4 by decide, show a 3 = 3 by decide] <;> ring

end CellCountProof

open OMA.S_oeis_a265723 CellCountProof in
theorem OMA.solution : type_of% @OMA.S_oeis_a265723.main := by
  refine ⟨?_, recurrence, generating⟩
  intro n
  rw [zpow_natCast]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · norm_num [even_count, pow_mul, pow_add]
    ring
  · norm_num [odd_count, pow_mul, pow_add]
