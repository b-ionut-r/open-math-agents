import OMAStatements.S_oeis_a134347

-- Problem: A134347: A007318^(-1) * A134346.
-- Upstream: formal-conjectures statements/oeis-a134347.lean:0 (declaration OMA.S_oeis_a134347.main)
-- Credit: @marcelopierry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_oeis_a134347

open OMA.S_oeis_a134347

lemma reduce (n k : ℕ) (hk : k ≤ n) : T n k = (n.choose k : ℤ) *
    ∑ t ∈ Finset.range (n - k + 1), (-1) ^ (n - k - t) * ((n - k).choose t : ℤ) *
      (2 ^ (k + t + 1) - 1) := by
  unfold T A134346
  rw [← Finset.sum_range_add_sum_Ico _ (show k ≤ n + 1 by omega)]
  have h0 : ∑ j ∈ Finset.range k, (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) *
      ((2 ^ (j + 1) - 1) * (j.choose k : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt hj]
    simp
  rw [h0, zero_add, Finset.sum_Ico_eq_sum_range, show n + 1 - k = n - k + 1 by omega,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_range] at ht
  have hc : n.choose (k + t) * (k + t).choose k = n.choose k * (n - k).choose t := by
    have := Nat.choose_mul (n := n) (k := k + t) (s := k) (by omega)
    rw [this, show k + t - k = t by omega]
  have hc' : (n.choose (k + t) : ℤ) * ((k + t).choose k : ℤ) =
      (n.choose k : ℤ) * ((n - k).choose t : ℤ) := by exact_mod_cast hc
  rw [show n - (k + t) = n - k - t by omega, show k + t + 1 = k + t + 1 from rfl]
  linear_combination ((-1 : ℤ) ^ (n - k - t) * (2 ^ (k + t + 1) - 1)) * hc'

lemma solve : ∀ n k : ℕ, k ≤ n →
    T n k = if k < n then 2 ^ (k + 1) * (n.choose k : ℤ) else 2 ^ (n + 1) - 1 := by
  intro n k hk
  rw [reduce n k hk]
  have alt (x : ℤ) : ∑ t ∈ Finset.range (n - k + 1),
      (-1 : ℤ) ^ (n - k - t) * ((n - k).choose t : ℤ) * x ^ t = (x - 1) ^ (n - k) := by
    rw [sub_eq_add_neg, add_pow]
    exact Finset.sum_congr rfl fun t _ => by ring
  have e : ∑ t ∈ Finset.range (n - k + 1), (-1 : ℤ) ^ (n - k - t) * ((n - k).choose t : ℤ) *
      (2 ^ (k + t + 1) - 1) = 2 ^ (k + 1) * (2 - 1) ^ (n - k) - (1 - 1) ^ (n - k) := by
    rw [← alt, ← alt, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e]
  rcases hk.lt_or_eq with h | rfl
  · simp [h, (Nat.sub_pos_of_lt h).ne']
    ring
  · simp
end OMA.P_oeis_a134347

theorem OMA.solution : type_of% @OMA.S_oeis_a134347.main := OMA.P_oeis_a134347.solve
