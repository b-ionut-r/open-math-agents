import OMAStatements.S_oeis_a177680
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a177680.main := by
  rintro n ⟨⟨p, hp, hp2, e⟩, q, hq, hq2, f⟩ g
  have := hp.eq_one_or_self_of_dvd 5
  have := hp2.eq_one_or_self_of_dvd 5
  have := hq.eq_one_or_self_of_dvd 5
  have := hq2.eq_one_or_self_of_dvd 5
  by_contra
  rcases (by omega : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with h | h | h | h <;> omega
