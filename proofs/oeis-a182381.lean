import OMAStatements.S_oeis_a182381
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a182381.main := by
  rintro C ⟨h1, -, hF⟩ h17 h29
  have k (p g : ℕ) (hp : p.Prime) (hd : p ∣ C) (hg : g.Coprime p) : g ^ (C - 1) ≡ 1 [MOD p] := by
    obtain ⟨e, r, hr, hCe⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : C ≠ 0) p hp.ne_one
    obtain ⟨b, hb, hb'⟩ := Nat.chineseRemainder ((Nat.Prime.coprime_iff_not_dvd hp).2 hr) g 1
    have hc : b.Coprime C := by
      rw [hCe]
      exact .mul_right (.pow_right e (by rw [Nat.Coprime, hb.gcd_eq]; exact hg))
        (by rw [Nat.Coprime, hb'.gcd_eq]; simp)
    exact (hb.pow (C - 1)).symm.trans ((hF b hc).of_dvd hd)
  have a := k 17 3 (by norm_num) h17 (by norm_num)
  have b := k 29 2 (by norm_num) h29 (by norm_num)
  unfold Nat.ModEq at a b
  rw [← Nat.div_add_mod (C - 1) 16, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod] at a
  rw [← Nat.div_add_mod (C - 1) 28, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod] at b
  have : (C - 1) % 16 = 0 := by
    have := Nat.mod_lt (C - 1) (show 16 > 0 by norm_num)
    interval_cases (C - 1) % 16 <;> simp_all
  have : (C - 1) % 28 = 0 := by
    have := Nat.mod_lt (C - 1) (show 28 > 0 by norm_num)
    interval_cases (C - 1) % 28 <;> simp_all
  exact ⟨C / 952, by omega⟩
