import OMAStatements.S_oeis_a290003
open OMA.S_oeis_a290003 in
theorem OMA.solution : type_of% @OMA.S_oeis_a290003.main := fun p hp h3 => by
  rw [a, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel, hp.divisors, Finset.sum_pair (by omega)]
  simp [term, firstChoose, hp.pos, show p + 1 + p - 1 = p + p by omega, Nat.add_div_right, Nat.choose_eq_zero_of_lt (by omega : 1 < p - 2),
    Nat.choose_eq_zero_of_lt (by omega : 2 < p - 1)]
