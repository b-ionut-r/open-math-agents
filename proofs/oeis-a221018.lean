import OMAStatements.S_oeis_a221018
theorem OMA.solution : type_of% @OMA.S_oeis_a221018.main := by
  rintro (_ | k) ⟨-, -, h1, h2⟩
  · simp
  have r (b d) (H : 0 < b ∧ ∀ g ≤ b, g ∣ b → d ∣ Nat.fib g → g = b) (hd : d ∣ Nat.fib b) :
      d ∣ k + 2 ∨ d ∣ k → b ∣ k + 1 := fun h => by
    rw [← H.2 _ (Nat.gcd_le_left _ H.1) (Nat.gcd_dvd_left ..)
      (Nat.fib_gcd .. ▸ Nat.dvd_gcd hd (h.elim (·.trans h1) (·.trans h2)))]
    exact Nat.gcd_dvd_right ..
  have := imp_iff_not_or.1 (r 6 4 (by decide) (by decide))
  have := imp_iff_not_or.1 (r 4 3 (by decide) (by decide))
  have : 2 ∣ k + 1 := by omega
  by_contra
  have : (k + 1) % 10 = 4 ∨ (k + 1) % 10 = 6 := by omega
  have := r 5 5 (by decide) (by decide) (by omega)
  omega
