import OMAStatements.S_oeis_a182208
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a182208.main := by
  rintro C ⟨h1, -, hF⟩ h7
  obtain ⟨e, r, hr, hCe⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : C ≠ 0) 7 (by norm_num)
  obtain ⟨b, hb, hb'⟩ := Nat.chineseRemainder ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hr) 3 1
  have hc : b.Coprime C := by
    rw [hCe]
    exact .mul_right (.pow_right e (by rw [Nat.Coprime, hb.gcd_eq]; norm_num))
      (by rw [Nat.Coprime, hb'.gcd_eq]; simp)
  have h := (hb.pow (C - 1)).symm.trans ((hF b hc).of_dvd h7)
  unfold Nat.ModEq at h
  rw [← Nat.div_add_mod (C - 1) 6, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod] at h
  have h6 : (C - 1) % 6 = 0 := by
    have := Nat.mod_lt (C - 1) (show 6 > 0 by norm_num)
    interval_cases (C - 1) % 6 <;> simp_all
  obtain ⟨k, rfl⟩ := h7
  exact ⟨(k - 1) / 6, 0, Or.inl (by omega)⟩
