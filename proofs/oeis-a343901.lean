import OMAStatements.S_oeis_a343901
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a343901.main := by
  intro n hn
  refine (Set.ncard_pos ((Set.finite_Iic (n.totient + 1)).subset ?_)).2 ⟨2, Nat.prime_two, one_dvd _⟩
  rintro p ⟨-, h⟩
  have := Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) h
  exact Set.mem_Iic.2 (by omega)
