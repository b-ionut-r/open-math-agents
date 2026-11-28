import OMAStatements.S_oeis_a189045
open OMA.S_oeis_a189045

theorem OMA.solution : type_of% @OMA.S_oeis_a189045.main := by
  rintro _ p _ ⟨_, m, k, hk, hm⟩ hp _ rfl rfl
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rcases hp.eq_two_or_odd' with rfl | ⟨r, rfl⟩
  · rcases (Nat.dvd_prime (by norm_num : Nat.Prime (2 * 2 + 1))).1 (hm ▸ dvd_pow_self m (by omega)) with rfl | rfl <;>
      simp [pow_succ] at hm
  · have : (2 * r + 1) * (2 * r + 1) = 4 * (r * r) + 4 * r + 1 := by ring
    rcases Nat.even_or_odd m with ⟨s, rfl⟩ | h
    · have : (s + s) ^ (j + 2) = 4 * (s ^ 2 * (s + s) ^ j) := by ring
      omega
    · obtain ⟨t, ht⟩ := h.pow (n := j + 2)
      omega
