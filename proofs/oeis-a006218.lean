import OMAStatements.S_oeis_a006218
open OMA.S_oeis_a006218 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a006218.main := fun n _ => calc
  _ = ∑ x ∈ Icc 1 n, a (n - x) := by
    rw [T, card_filter, sum_product]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_product, a, sum_subset (f := fun k => (n - x) / k) (Icc_subset_Icc_right (n.sub_le x))
      fun k hk hk' => Nat.div_eq_of_lt (by simp at hk hk'; omega)]
    refine sum_congr rfl fun d hd => ?_
    simp only [← card_filter]
    rw [show (Icc 2 n).filter (fun l => x + (l - 1) * d ≤ n) = Icc 2 ((n - x) / d + 1) by
      ext l
      simp at hx hd ⊢
      have := Nat.le_div_iff_mul_le hd.1 (x := l - 1) (y := n - x)
      have := Nat.div_le_self (n - x) d
      omega]
    simp
  _ = _ := sum_nbij' (n - ·) (n - ·) (by intro x; simp; omega) (by intro x; simp; omega)
    (by intro x; simp; omega) (by intro x; simp; omega) fun _ _ => rfl
