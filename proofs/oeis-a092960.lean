import OMAStatements.S_oeis_a092960
import Mathlib
theorem OMA.solution : type_of% @OMA.S_oeis_a092960.main := fun n _ => ⟨2 ^ n + 1, 2, 2 ^ n, by simp, le_rfl, by
  rw [OMA.S_oeis_a092960.gpSumPlusOne, ← Finset.mul_sum, Nat.geomSum_eq le_rfl]
  obtain ⟨b, h⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow (n := n))
  simp [h]
  ring⟩
