import OMAStatements.S_oeis_a393833
import Mathlib
open OMA.S_oeis_a393833
theorem OMA.solution : type_of% @OMA.S_oeis_a393833.main := fun n hn => by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p, -, hp, h⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := n) (a := 1) isUnit_one 0
  refine ⟨p ^ (2 * n + 1), pow_pos hp.pos _, by simp [Nat.divisors_prime_pow hp], ?_⟩
  rw [List.eq_replicate_iff.2 (⟨rfl, fun b hb => ?_⟩ : _ ∧ ∀ b ∈ residues n (p ^ (2 * n + 1)), b = 1 % n),
    List.reverse_replicate]
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hb
  obtain ⟨j, -, rfl⟩ := (Nat.mem_properDivisors_prime_pow hp _).1 ((Finset.mem_sort _).1 hd)
  simpa [Nat.ModEq] using ((ZMod.natCast_eq_natCast_iff p 1 n).1 (by simpa using h)).pow j
