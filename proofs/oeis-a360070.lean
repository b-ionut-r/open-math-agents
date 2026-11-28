import OMAStatements.S_oeis_a360070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a360070.main := by
  rintro n hn ⟨P, hP⟩ hsq
  have s := P.parts_sum
  rw [OMA.S_oeis_a360070.SameMeans, Multiset.toFinset_sum_count_eq, s] at hP
  have c (t : Multiset ℕ) (h : t ≤ P.parts) : t.card ≤ t.sum := by
    simpa using Multiset.card_nsmul_le_sum (a := 1) fun x hx => P.parts_pos (Multiset.mem_of_le h hx)
  have hk : P.parts.card ≠ 0 := by rintro h; simp_all; omega
  have hd : P.parts.toFinset.card ≠ 0 := by simpa using hk
  rw [div_eq_div_iff (by exact_mod_cast hk) (by exact_mod_cast hd)] at hP
  have e : n * P.parts.toFinset.card = P.parts.card * P.parts.card := by exact_mod_cast hP
  have := c _ le_rfl
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) ((hsq.dvd_pow_iff_dvd two_ne_zero).1 ⟨_, by rw [sq, ← e]⟩)
  have : P.parts.toFinset.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    simp only [Multiset.mem_toFinset] at ha hb
    have h (x) (hx : x ∈ P.parts) : x = 1 := by
      have h1 := c _ (Multiset.erase_le x P.parts)
      rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one] at h1
      rw [← Multiset.cons_erase hx, Multiset.sum_cons] at s
      have := P.parts_pos hx
      omega
    rw [h a ha, h b hb]
  nlinarith
