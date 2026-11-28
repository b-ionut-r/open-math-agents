import OMAReductions.R_OeisA238568_conjecture_2_R1

-- Step OeisA238568.conjecture_2.R1.H1
-- The prime counts π(41k) are assembled from per-window counts checked by the kernel.

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private lemma a_41 : OeisA238568.a 41 = 1 := by
  let d := [13, 9, 8, 8, 8, 7, 8, 5, 7, 7, 7, 7, 5, 6, 7, 7, 6, 5, 7, 4, 8, 5, 6, 6, 6, 7, 6, 4, 6,
    6, 4, 9, 3, 4, 6, 6, 7, 5, 6, 8]
  have hd : ∀ i < 40, Nat.count (fun j => Nat.Prime (i * 41 + 1 + j)) 41 = d[i]! := by
    intro i hi; interval_cases i <;> decide +kernel
  have hc : ∀ i ≤ 40, Nat.primeCounting (i * 41) = (d.take i).sum := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      unfold Nat.primeCounting Nat.primeCounting' at ih ⊢
      rw [show (i + 1) * 41 + 1 = i * 41 + 1 + 41 by ring, Nat.count_add, ih (by omega),
        hd i (by omega), List.sum_take_succ _ _ (by simp [d]; omega)]
      have : i < 40 := by omega
      simp [d, List.getElem?_eq_getElem, this]
  unfold OeisA238568.a
  rw [Finset.filter_congr fun k hk => by rw [hc k (by simp at hk; omega)]]
  decide +kernel

theorem OMA.solution : OMA.R_OeisA238568_conjecture_2_R1.H1 := by
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right; exact a_41
  all_goals decide +kernel
