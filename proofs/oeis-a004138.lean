import OMAStatements.S_oeis_a004138
import Mathlib

open OMA.S_oeis_a004138 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a004138.main := by
  rw [show ∀ F : PowerSeries ℚ, F * ((X - 1) * (2 * X ^ 4 - X ^ 3 + X ^ 2 + X - 1)) =
    F - 2 * (X * F) + 2 * (X ^ 3 * F) - 3 * (X ^ 4 * F) + 2 * (X ^ 5 * F) from fun _ => by ring]
  ext (_ | _ | _ | _ | _ | n)
  all_goals simp [← map_ofNat C, coeff_X_pow_mul', coeff_X_pow, a, add_assoc]
  all_goals norm_num
  ring
