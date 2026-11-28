import OMAStatements.S_oeis_a182515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a182515.main := by
  rintro C ⟨h1, -, hF⟩ h23 h67
  obtain ⟨e, r, hr, hCe⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : C ≠ 0) 67 (by norm_num)
  obtain ⟨b, hb, hb'⟩ := Nat.chineseRemainder ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hr) 2 1
  have hc : b.Coprime C := by
    rw [hCe]
    exact .mul_right (.pow_right e (by rw [Nat.Coprime, hb.gcd_eq]; norm_num))
      (by rw [Nat.Coprime, hb'.gcd_eq]; simp)
  have h := (hb.pow (C - 1)).symm.trans ((hF b hc).of_dvd h67)
  unfold Nat.ModEq at h
  rw [← Nat.div_add_mod (C - 1) 66, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod] at h
  have : (C - 1) % 66 = 0 := by
    have := Nat.mod_lt (C - 1) (show 66 > 0 by norm_num)
    interval_cases (C - 1) % 66 <;> simp_all
  obtain ⟨k, rfl⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h23 h67
  exact ⟨k / 66, by omega⟩
