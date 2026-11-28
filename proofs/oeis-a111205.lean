import OMAStatements.S_oeis_a111205
import Mathlib
theorem OMA.solution : type_of% @OMA.S_oeis_a111205.main := Set.infinite_of_forall_exists_gt fun N =>
  ⟨(3 * N + 4) ^ 2 + 2, ⟨by nlinarith, fun hp => (hp.eq_one_or_self_of_dvd 3 ⟨3 * N ^ 2 + 8 * N + 6, by ring⟩).elim
    (by omega) (by intro; nlinarith [Nat.pow_le_pow_left (by omega : 4 ≤ 3 * N + 4) 2]), 3 * N + 4, by omega,
    by ring_nf; omega, lt_of_lt_of_le (by norm_num : 1 < 3) (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega))
      (Nat.dvd_gcd ⟨3 * N ^ 2 + 8 * N + 6, by ring⟩ ⟨2 * N + 3, by ring⟩))⟩, by nlinarith⟩
