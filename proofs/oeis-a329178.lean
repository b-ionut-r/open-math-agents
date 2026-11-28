import OMAStatements.S_oeis_a329178
import Mathlib

open PowerSeries OMA.S_oeis_a329178 in
theorem OMA.solution : type_of% @OMA.S_oeis_a329178.main := by
  have s (n : ℕ) : a (n + 1) = a n + padovan (n + 6) * padovan (n + 8) := Finset.sum_range_succ _ _
  have p (k : ℕ) : padovan (k + 3) = padovan (k + 1) + padovan k := rfl
  refine ⟨?_, fun n h => ?_⟩
  · dsimp only
    ring_nf
    ext n
    rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, coeff_succ_mul_X, coeff_X_pow_mul', coeff_succ_X_mul, coeff_C_mul, -eq_intCast, s, p] <;> first | ring1 | norm_num [a, padovan, Finset.sum_range_succ]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    simp [s, p]
    ring
