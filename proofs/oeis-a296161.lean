import OMAStatements.S_oeis_a296161
open OMA.S_oeis_a296161

theorem OMA.solution : type_of% @OMA.S_oeis_a296161.main := fun n hn => by
  have s (x m : ℕ) (hm : m ≤ x) : ((∑ i ∈ Finset.Icc 1 m, (x - i) * (i % 2) : ℕ) : ℤ) =
      ((m + 1) / 2 : ℕ) * x - (((m + 1) / 2 : ℕ) : ℤ) ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih (by omega), Nat.cast_mul,
        Nat.cast_sub (show m + 1 ≤ x by omega)]
      obtain ⟨K, h | h⟩ : ∃ K, m + 1 = 2 * K ∨ m + 1 = 2 * K + 1 := ⟨(m + 1) / 2, by omega⟩
      · rw [show (m + 1 + 1) / 2 = K by omega, show (m + 1) / 2 = K by omega, h, Nat.mul_mod_right]
        ring
      · rw [show (m + 1 + 1) / 2 = K + 1 by omega, show (m + 1) / 2 = K by omega, h,
          show (2 * K + 1) % 2 = 1 by omega]
        push_cast
        ring
  have c (x : ℕ) : (a x : ℤ) = (((x / 2 + 1) / 2 : ℕ) : ℤ) * x - (((x / 2 + 1) / 2 : ℕ) : ℤ) ^ 2 :=
    s x (x / 2) (Nat.div_le_self x 2)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  rw [show m + 9 - 1 = m + 8 from rfl, show m + 9 - 4 = m + 5 from rfl, show m + 9 - 5 = m + 4 from rfl,
    show m + 9 - 8 = m + 1 from rfl, show m + 9 - 9 = m from rfl, c, c, c, c, c, c,
    show ((m + 9) / 2 + 1) / 2 = ((m + 1) / 2 + 1) / 2 + 2 by omega,
    show ((m + 8) / 2 + 1) / 2 = (m / 2 + 1) / 2 + 2 by omega,
    show ((m + 5) / 2 + 1) / 2 = ((m + 1) / 2 + 1) / 2 + 1 by omega,
    show ((m + 4) / 2 + 1) / 2 = (m / 2 + 1) / 2 + 1 by omega]
  push_cast
  ring
