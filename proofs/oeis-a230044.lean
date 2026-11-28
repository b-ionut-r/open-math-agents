import OMAStatements.S_oeis_a230044

open OMA.S_oeis_a230044 in
theorem OMA.solution : type_of% @OMA.S_oeis_a230044.main := by
  have t (m) : 2 * T m = m * (m + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  have it {k s m} (h : k + s ^ 2 = T m) (j : ℕ) : ∃ m' s', k + s' ^ 2 = T m' ∧ j ≤ s' := by
    induction j with
    | zero => exact ⟨m, s, h, Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨m, s, h, hj⟩ := ih
      refine ⟨3 * m + 4 * s + 1, 2 * m + 3 * s + 1, ?_, by omega⟩
      have := t m
      have := t (3 * m + 4 * s + 1)
      nlinarith
  ext k
  constructor
  · rintro ⟨s, m, h⟩
    obtain ⟨m, s, h, hs⟩ := it h (k + 1)
    have hq : Nat.sqrt (T m) = s := (Nat.eq_sqrt.2 ⟨by nlinarith, by nlinarith⟩).symm
    refine ⟨m, Nat.pos_of_ne_zero ?_, by rw [A064784, hq, ← h]; omega⟩
    rintro rfl
    simp [T] at h
    omega
  · rintro ⟨n, -, rfl⟩
    have := Nat.sqrt_le' (T n)
    exact ⟨Nat.sqrt (T n), n, by rw [A064784]; omega⟩
