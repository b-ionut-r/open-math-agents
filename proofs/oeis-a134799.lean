import OMAStatements.S_oeis_a134799
import Mathlib

open OMA.S_oeis_a134799 in
theorem OMA.solution : type_of% @OMA.S_oeis_a134799.main := by
  have key (n : ℕ) : ∃ p : ℤ, ¬ 3 ∣ p ∧ iterate n = p / ((3 * term n : ℕ) : ℤ) := by
    induction n with
    | zero => exact ⟨1, by norm_num, by norm_num [iterate, term]⟩
    | succ n ih =>
      obtain ⟨p, hp, h⟩ := ih
      have ht : term (n + 1) = 3 * term n ^ 3 := by
        unfold term
        rw [← pow_mul, ← pow_succ']
        have := Nat.odd_iff.mp (Odd.pow (n := n) (by decide : Odd 3))
        rw [pow_succ]; congr 1; omega
      have h2 : ((3 * term n : ℕ) : ZMod 2) = 1 := by
        simp [term, show (3 : ZMod 2) = 1 by decide]
      obtain ⟨q, hq⟩ : (2 : ℤ) ∣ p * ((3 * term n : ℕ) ^ 2 - p ^ 2) := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_; push_cast at h2 ⊢; rw [h2]
        generalize (p : ZMod 2) = x; revert x; decide
      refine ⟨q, fun h3 => hp ?_, ?_⟩
      · refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 ?_
        replace h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h3
        have := congrArg (Int.cast : ℤ → ZMod 3) hq
        push_cast at this
        rw [h3, mul_zero, show (3 : ZMod 3) = 0 by decide, zero_mul] at this
        generalize (p : ZMod 3) = x at *; revert x; decide
      · rw [iterate, h, ht]
        push_cast at hq ⊢
        have : (term n : ℚ) ≠ 0 := by simp [term]
        have hq' : (p : ℚ) * ((3 * term n) ^ 2 - p ^ 2) = 2 * q := by exact_mod_cast hq
        field_simp
        linear_combination hq'
  intro n
  obtain ⟨p, hp, h⟩ := key n
  have c := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 fun h => hp (Int.natCast_dvd.2 h)).symm
  rw [h]
  have := Rat.den_div_eq_of_coprime (a := p) (b := (3 * term n : ℕ)) (by unfold term; positivity)
    (by rw [Int.natAbs_natCast, term]; exact c.mul_right (c.pow_right _))
  exact_mod_cast this
