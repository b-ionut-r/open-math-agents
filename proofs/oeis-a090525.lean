import OMAStatements.S_oeis_a090525
import Mathlib
theorem OMA.solution : type_of% @OMA.S_oeis_a090525.main := fun n hn hz => by
  have h : 4 ≤ n ^ n := le_trans (by nlinarith : 4 ≤ n ^ 2) (Nat.pow_le_pow_right (by omega) hn)
  have := Nat.sInf_mem (s := {k | (n ^ n / k).Prime}) ⟨n ^ n / 2, by
    generalize n ^ n = N at *
    show (N / (N / 2)).Prime
    rw [Nat.div_eq_of_lt_le (k := 2) (by omega) (by omega)]
    norm_num⟩
  rw [show sInf _ = 0 from hz] at this
  norm_num at this
