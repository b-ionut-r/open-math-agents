import OMAStatements.S_oeis_a158960

open OMA.S_oeis_a158960 in
theorem OMA.solution : type_of% @OMA.S_oeis_a158960.main := by
  have r (n : ℕ) : ∃ p : ℤ, hermiteAtOneFifth n = p / 5 ^ n ∧ ¬ 5 ∣ p := by
    induction n using Nat.twoStepInduction with
    | zero => exact ⟨1, by simp [hermiteAtOneFifth], by norm_num⟩
    | one => exact ⟨2, by simp [hermiteAtOneFifth], by norm_num⟩
    | more n ih ih1 =>
      obtain ⟨p, hp, h5⟩ := ih
      obtain ⟨q, hq, h5'⟩ := ih1
      refine ⟨2 * q - 50 * (n + 1) * p, ?_, fun h => by
        have := dvd_add h (dvd_mul_right 5 (10 * (n + 1) * p)); ring_nf at this; omega⟩
      rw [hermiteAtOneFifth, hq, hp]
      push_cast
      field_simp
      ring
  intro n
  obtain ⟨p, hp, h5⟩ := r n
  have := Rat.den_div_eq_of_coprime (a := p) (b := 5 ^ n) (by positivity)
    (by rw [Int.natAbs_pow]; exact .pow_right _ (Nat.prime_five.coprime_iff_not_dvd.2 (by omega)).symm)
  push_cast at this
  rw [hp]
  exact_mod_cast this
