import OMAStatements.S_oeis_a059324
open OMA.S_oeis_a059324 in
theorem OMA.solution : type_of% @OMA.S_oeis_a059324.main := by
  rintro n ⟨-, hn⟩ ⟨p, q, hp, hq, hpq, e⟩
  have e : q + 4 = p ^ 2 + 6 * n := by zify; linarith
  by_cases h3 : p = 3
  · subst h3; exact hn (by convert hq using 1; omega)
  have : p ^ 2 % 3 = 1 := by
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
    · cases hp.eq_one_or_self_of_dvd 3 (by omega) <;> omega
    all_goals simp [Nat.pow_mod, h]
  cases hq.eq_one_or_self_of_dvd 3 (by omega) <;> nlinarith [hp.two_le]
