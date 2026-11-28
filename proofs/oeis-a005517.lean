import OMAStatements.S_oeis_a005517
import Mathlib

open PowerSeries OMA.S_oeis_a005517 in
theorem OMA.solution : type_of% @OMA.S_oeis_a005517.main := by
  have r (k : ℕ) : A005517 (1 + (k + 5)) = A005517 (1 + (k + 2)) * 5 := by
    rw [show 1 + (k + 5) = k + 6 by omega, add_comm 1, mul_comm]
    unfold A005517
    rw [show (k + 6) % 3 = (k + 2 + 1) % 3 by omega]
    split_ifs <;> (try omega) <;> (try rw [mul_left_comm]) <;> rw [← pow_succ'] <;> congr 2 <;> omega
  ring_nf
  ext n
  rcases n with _ | _ | _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, coeff_succ_mul_X, r] <;> norm_num [A005517]
