import OMAStatements.S_oeis_a162457
import Mathlib
theorem OMA.solution : type_of% @OMA.S_oeis_a162457.main := by
  have (i : ℕ) : ∃ p, p.Prime ∧ 10 ^ i ≤ p ∧ p < 10 ^ (i + 1) := by
    obtain ⟨p, h, l, u⟩ := Nat.exists_prime_lt_and_le_two_mul (10 ^ i) (by positivity)
    exact ⟨p, h, l.le, by rw [pow_succ]; omega⟩
  choose p hp using this
  refine Set.infinite_of_injective_forall_mem (f := fun k => ∏ i ∈ Finset.range (k + 1), p i)
    (strictMono_nat_of_lt_succ fun k => ?_).injective fun k => ⟨k + 1, by omega, p, fun i _ => hp i, rfl⟩
  rw [Finset.prod_range_succ _ (k + 1)]
  exact lt_mul_of_one_lt_right (Finset.prod_pos fun i _ => (hp i).1.pos) (hp _).1.one_lt
