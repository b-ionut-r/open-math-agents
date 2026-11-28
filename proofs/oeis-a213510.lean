import OMAStatements.S_oeis_a213510
open OMA.S_oeis_a213510

theorem OMA.solution : type_of% @OMA.S_oeis_a213510.main := fun n _ => by
  have d (i : ℕ) : inclusiveDepth i = Nat.clog 3 (3 + 2 * i) := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
    rcases i with _ | i
    · rw [inclusiveDepth, show 3 + 2 * 0 = 3 ^ 1 from rfl, Nat.clog_pow 3 1 (by norm_num)]
    rw [inclusiveDepth, ih (i / 3) (by omega)]
    have hu := Nat.le_pow_clog (b := 3) (by norm_num) (3 + 2 * (i / 3))
    have hl := Nat.pow_pred_clog_lt_self (b := 3) (by norm_num) (x := 3 + 2 * (i / 3)) (by omega)
    have hc : 0 < Nat.clog 3 (3 + 2 * (i / 3)) := Nat.clog_pos (by norm_num) (by omega)
    generalize Nat.clog 3 (3 + 2 * (i / 3)) = c at *
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    have := Nat.odd_iff.1 (Odd.pow (n := k) (by decide : Odd 3))
    have := pow_succ 3 k
    have := pow_succ 3 (k + 1)
    exact le_antisymm ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by simp at hl; omega))
      ((Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega))
  exact Finset.sum_congr rfl fun i _ => d i
