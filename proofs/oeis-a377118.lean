import OMAStatements.S_oeis_a377118
import Mathlib

open OMA.S_oeis_a377118 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377118.main) := fun h => by
  obtain ⟨⟨k, hk⟩, -⟩ := (h 2 Nat.prime_two).2 [1] (by decide)
  have h0 := Nat.nth_count (p := fun n => 2 ∣ a n) (n := 0) (by decide)
  have h2 := Nat.nth_count (p := fun n => 2 ∣ a n) (n := 2) (by decide)
  rw [show Nat.count (fun n => 2 ∣ a n) 2 = 1 by decide] at h2
  have := hk 0
  simp at h0
  simp [gap, h0, h2, Nat.mod_one] at this
