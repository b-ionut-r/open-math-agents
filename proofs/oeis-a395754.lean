import OMAStatements.S_oeis_a395754
import Mathlib
open UniqueFactorizationMonoid
theorem OMA.solution : type_of% @OMA.S_oeis_a395754.main := fun n _ h =>
  Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun k hk => by
    obtain ⟨_, hk, h1, h2⟩ := Finset.mem_filter.1 hk
    have t := (Nat.prime_iff.1 Nat.prime_two).irreducible
    refine Nat.not_even_iff_odd.2 h (even_iff_two_dvd.2 ?_)
    by_cases e : 2 ∣ k
    · exact ((dvd_radical_iff_of_irreducible t hk.ne').2 e).trans h1
    · exact ((dvd_radical_iff_of_irreducible t k.succ_ne_zero).2 (by omega)).trans h2)
