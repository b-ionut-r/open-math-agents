import OMAStatements.S_oeis_a394454
import Mathlib
open OMA.S_oeis_a394454
theorem OMA.solution : type_of% @OMA.S_oeis_a394454.main := by
  have I (p) (hp : p.Prime) : {n : ℕ | 1 ≤ n ∧ p ∣ n.centralBinom}.Infinite := Set.infinite_of_forall_exists_gt fun B => by
    have := Nat.mul_le_mul_right (B + 1) hp.two_le
    exact ⟨_, ⟨by omega, (show p ∣ p * (B + 1) - 1 + 1 by rw [Nat.sub_add_cancel (by omega)]; simp).trans
      (Nat.succ_dvd_centralBinom _)⟩, by omega⟩
  refine ⟨I, fun B N => ?_⟩
  obtain ⟨p, hB, hp⟩ := Nat.exists_infinite_primes (B + 1)
  obtain ⟨n, ⟨-, h⟩, hn⟩ := (I p hp).exists_gt N
  exact ⟨n, hn, (show B < p by omega).trans_le (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
    (hp.mem_primeFactors h (Nat.centralBinom_pos n).ne'))⟩
