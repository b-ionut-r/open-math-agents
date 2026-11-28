import OMAStatements.S_oeis_a381006

open OMA.S_oeis_a381006 in
theorem OMA.solution : type_of% @OMA.S_oeis_a381006.main := by
  rintro (_ | m) hn
  · omega
  have e (k : ℕ) : 2 ^ (2 * m + 2 * m + k) = 2 ^ (2 * m) * 2 ^ (2 * m) * 2 ^ k := by rw [pow_add, pow_add]
  have v1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
  have v2 := Nat.le_mul_self (2 ^ (2 * m))
  simp only [legA, legB, hyp, show 4 * (m + 1) = 2 * m + 2 * m + 4 by ring, show 2 * m + 2 * m + 4 - 2 = 2 * m + 2 * m + 2 by omega,
    show 2 * (m + 1) = 2 * m + 2 by ring, e, pow_add]
  generalize hv : 2 ^ (2 * m) = v at *
  generalize hw : v * v = w at *
  norm_num
  have hB : Odd (w * 16 - w * 4 - v * 4 - 1) := ⟨w * 6 - v * 2 - 1, by omega⟩
  have key (g : ℕ) (gB : g ∣ w * 16 - w * 4 - v * 4 - 1) (gC : g ∣ w * 16 + w * 4 + v * 4 + 1) : g = 1 := by
    have c := Nat.coprime_two_right.2 (hB.of_dvd_nat gB)
    have cv : Nat.Coprime g v := hv ▸ c.pow_right _
    refine (Nat.Coprime.mul_right (hw ▸ cv.mul_right cv) (c.pow_right 5)).eq_one_of_dvd ?_
    have := Nat.dvd_add gB gC
    rwa [show w * 16 - w * 4 - v * 4 - 1 + (w * 16 + w * 4 + v * 4 + 1) = w * 2 ^ 5 by omega] at this
  exact key _ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _)
