import OMAStatements.S_oeis_a045626
import Mathlib

open OMA.S_oeis_a045626 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a045626.main := by
  rw [show ∀ F : PowerSeries ℚ, F * ((1 + X) * (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + X ^ 4)) =
    F - X * F - X ^ 2 * F - X ^ 3 * F - X ^ 4 * F + X ^ 5 * F from fun _ => by ring]
  ext (_ | _ | _ | _ | _ | n)
  all_goals simp [← map_ofNat C, coeff_X_pow_mul', coeff_X_pow, a, add_assoc]
  all_goals norm_num
  ring
