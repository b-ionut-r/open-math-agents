import OMAStatements.S_oeis_a173526
open OMA.S_oeis_a173526
theorem OMA.solution : type_of% @OMA.S_oeis_a173526.main := ⟨by simp [a, A053827], fun i j hj => by
  rcases Nat.eq_zero_or_pos (6 * i + j) with h | h
  · simp [show i = 0 by omega, show j = 0 by omega]
  simp [a, A053827, Nat.digits_def' (by norm_num : 1 < 6) h, show (6 * i + j) % 6 = j by omega,
    show (6 * i + j) / 6 = i by omega]
  omega⟩
