import OMAReductions.R_OeisA262813_conjecture_2_R1

/-!
# Step H1 of the reduction OeisA262813.conjecture_2.R1

At each of the seven indices the three sums defining `OeisA262813.a` are truncated to
`range (min (n+1) 7)`, `range (min (n+1) 18)` and `Ico 1 (min (n+1) 25)` (beyond these every
summand vanishes) and the truncated sums are evaluated by the kernel.
-/

theorem OMA.solution : OMA.R_OeisA262813_conjecture_2_R1.H1 := by
  intro n hn
  have h : ∀ X Y Z, X ≤ n + 1 → Y ≤ n + 1 → 1 ≤ Z → Z ≤ n + 1 → n < X ^ 3 → n < Y ^ 2 →
      n < Z * (Z + 1) / 2 → OeisA262813.a n = ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
        ∑ z ∈ Finset.Ico 1 Z, if x ^ 3 + y ^ 2 + Nat.triangular z == n then 1 else 0 := by
    intro X Y Z hX hY h1 hZ hx hy hz
    unfold OeisA262813.a
    rw [← Finset.sum_range_add_sum_Ico _ hX, Finset.sum_eq_zero (s := .Ico X _) fun x h => Finset.sum_eq_zero
      fun y _ => Finset.sum_eq_zero fun z _ => by
        have := Nat.pow_le_pow_left (Finset.mem_Ico.1 h).1 3; simp; omega, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_range_add_sum_Ico _ hY, Finset.sum_eq_zero (s := .Ico Y _) fun y h => Finset.sum_eq_zero
      fun z _ => by have := Nat.pow_le_pow_left (Finset.mem_Ico.1 h).1 2; simp; omega, add_zero]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_Ico_consecutive _ h1 hZ, Finset.sum_eq_zero (s := .Ico Z _) fun z h => by
      have := Nat.div_le_div_right (c := 2) (Nat.mul_le_mul (Finset.mem_Ico.1 h).1
        (Nat.add_le_add_right (Finset.mem_Ico.1 h).1 1))
      simp [Nat.triangular]; omega, add_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rw [h (min (n + 1) 7) (min (n + 1) 18) (min (n + 1) 25) (by omega) (by omega) (by omega)
    (by omega)] <;> rcases hn with h | h | h | h | h | h | h <;> subst h <;> decide +kernel
