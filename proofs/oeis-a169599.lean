import OMAStatements.S_oeis_a169599

theorem OMA.solution : type_of% @OMA.S_oeis_a169599.main := by
  intro n _ _ p hp hq h
  obtain rfl : p = 6 * n + 5 := by
    rcases lt_trichotomy p (6 * n + 5) with _ | _ | _ <;> first | assumption | nlinarith
  have := hp.eq_one_or_self_of_dvd 29
  have := hq.eq_one_or_self_of_dvd 29
  omega
