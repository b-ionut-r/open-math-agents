import OMAStatements.S_oeis_a289873
import Mathlib

open PowerSeries OMA.S_oeis_a289873 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289873.main := by
  have s (k : ℕ) : a (k + 6) = a k + 4 * k + 12 := by
    simp only [a, show (k + 6) % 6 = k % 6 by omega]
    push_cast
    ring
  ring_nf
  ext n
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, coeff_succ_mul_X, s] <;> norm_num [a] <;> ring
