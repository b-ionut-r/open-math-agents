import OMAStatements.S_oeis_a239293
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

open OMA.S_oeis_a239293 in
theorem OMA.solution : type_of% @OMA.S_oeis_a239293.main := by
  intro n hn
  have e : (n : ZMod (n + 1)) = -1 := eq_neg_of_add_eq_zero_left (by exact_mod_cast ZMod.natCast_self (n + 1))
  unfold a
  constructor
  · intro h
    have := Nat.sInf_mem (Nat.nonempty_of_sInf_eq_succ h)
    rw [h] at this
    obtain ⟨-, hc, hm⟩ := this
    refine ⟨?_, hc⟩
    by_contra ho
    rw [← ZMod.natCast_eq_natCast_iff] at hm
    push_cast at hm
    rw [e, (Nat.not_odd_iff_even.1 ho).neg_one_pow] at hm
    have : ((2 : ℕ) : ZMod (n + 1)) = 0 := by push_cast; linear_combination hm
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 this)
    exact hc.2 (by rw [show n + 1 = 2 by omega]; exact Nat.prime_two)
  · rintro ⟨ho, hc⟩
    have hm : n + 1 ∈ {c | n < c ∧ IsComposite c ∧ n ^ c ≡ n [MOD c]} :=
      ⟨by omega, hc, by rw [← ZMod.natCast_eq_natCast_iff]; push_cast; rw [e, ho.neg_one_pow]⟩
    exact le_antisymm (Nat.sInf_le hm) (Nat.sInf_mem ⟨_, hm⟩).1
