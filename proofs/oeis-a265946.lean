import OMAStatements.S_oeis_a265946
import Mathlib
open OMA.S_oeis_a265946
theorem OMA.solution : type_of% @OMA.S_oeis_a265946.main := fun n hn hr => by
  have hs : collatz^[stop n] n = 1 := Nat.sInf_mem hr
  have h := Finset.sum_range_sub (fun i => ((collatz^[i] n : ℕ) : ℤ)) (stop n)
  have : ∑ i ∈ Finset.range (stop n), (max (diff n i) 0 + min (diff n i) 0) = 1 - n := by
    simp only [max_add_min, add_zero]; simpa [diff, hs] using h
  rw [Finset.sum_add_distrib] at this
  rw [a, a, if_neg (by omega), if_pos (by omega), show 2 * n / 2 = n by omega,
    show (2 * n - 1 + 1) / 2 = n by omega]
  linarith
