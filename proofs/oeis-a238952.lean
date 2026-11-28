import OMAStatements.S_oeis_a238952
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a238952.main := by
  intro n hn
  have e : (Finset.Icc 1 (n / 2)).filter (· ∣ n) = n.properDivisors := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_properDivisors]
    refine ⟨fun h => ⟨h.2, by omega⟩, ?_⟩
    rintro ⟨⟨_ | _ | k, rfl⟩, h⟩ <;> simp at h hn ⊢
    exact ⟨Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hn), (Nat.le_div_iff_mul_le two_pos).2 (by nlinarith)⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have k (i : ℕ) : (m + 1) / i - (m + 1 - 1) / i = if i ∣ m + 1 then 1 else 0 := by
    rw [Nat.succ_div]; simp
  simp only [OMA.S_oeis_a238952.arcs, k, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, e]
  rw [← Nat.cons_self_properDivisors m.succ_ne_zero, Finset.sum_cons, Finset.card_eq_sum_ones (m + 1).properDivisors,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => by
    rw [← Nat.cons_self_properDivisors (Nat.pos_of_mem_properDivisors hi).ne', Finset.card_cons, add_comm]
