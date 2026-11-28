import OMAStatements.S_oeis_a129439
open OMA.S_oeis_a129439 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a129439.main := fun n k hk => by
  have c (m : ℕ) (h : m ≤ n) : D m = ∏ d ∈ range (n + 1), d ^ (m / d) := by
    induction m with
    | zero => simp [D]
    | succ m ih =>
      have e : (m + 1).divisors = (range (n + 1)).filter (· ∣ m + 1) := by
        ext d
        simp only [Nat.mem_divisors, mem_filter, mem_range]
        exact ⟨fun h' => ⟨by have := Nat.le_of_dvd (by omega) h'.1; omega, h'.1⟩, fun h' => ⟨h'.2, by omega⟩⟩
      rw [show D (m + 1) = D m * ∏ d ∈ (m + 1).divisors, d from prod_range_succ _ _, ih (by omega), e,
        prod_filter, ← prod_mul_distrib]
      exact prod_congr rfl fun d _ => by rw [Nat.succ_div, pow_add]; split_ifs <;> simp
  rw [c (n - k) (by omega), c k hk, c n le_rfl, ← prod_mul_distrib]
  exact prod_dvd_prod_of_dvd _ _ fun d _ => by
    rw [← pow_add]
    exact pow_dvd_pow _ (Nat.div_add_div_le_add_div.trans_eq (by rw [Nat.sub_add_cancel hk]))
