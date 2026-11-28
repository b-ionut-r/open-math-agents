import OMAStatements.S_oeis_a103777
open OMA.S_oeis_a103777
theorem OMA.solution : type_of% @OMA.S_oeis_a103777.main := fun k ⟨h₀, h₁, h₂, h₃⟩ => by
  have c (j) (hj : 3 ≤ j % 5) (hp : (f j).Prime) : False := by
    have : f j % 5 = 0 := by
      rcases (by omega : j % 5 = 3 ∨ j % 5 = 4) with h | h <;> simp [f, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (Nat.dvd_of_mod_eq_zero this)
    unfold f at this; nlinarith [hj.trans (Nat.mod_le j 5)]
  rcases (by omega : 3 ≤ k % 5 ∨ 3 ≤ (k + 1) % 5 ∨ 3 ≤ (k + 2) % 5 ∨ 3 ≤ (k + 3) % 5) with
    h | h | h | h <;> exact c _ h ‹_›
