import OMAStatements.S_oeis_a266225
import Mathlib

open scoped Classical in
open OMA.S_oeis_a266225 in
theorem OMA.solution : type_of% @OMA.S_oeis_a266225.main := by
  intro n hn
  obtain ⟨q, hq1, hq2, hq3⟩ := Nat.forall_exists_prime_gt_and_modEq (2 * (primeAt n + 1)) (a := primeAt n)
    (by omega : primeAt n + 1 ≠ 0) (by simp)
  have hm : q % (primeAt n + 1) = primeAt n := Eq.trans hq3 (Nat.mod_eq_of_lt (by omega))
  have hd := Nat.div_add_mod q (primeAt n + 1)
  have : 2 ≤ q / (primeAt n + 1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  generalize q / (primeAt n + 1) = d at *
  have hex : ∃ x, qualifies n x := ⟨d + 1, by omega, by
    rw [show primeAt n * (d + 1) + (d + 1) - 1 = (primeAt n + 1) * d + primeAt n by
      rw [show primeAt n * (d + 1) + (d + 1) = (primeAt n + 1) * d + primeAt n + 1 by ring]; rfl]
    rw [hm] at hd
    rwa [hd]⟩
  rw [a, dif_pos hex]
  exact_mod_cast (Nat.find_spec hex).1
