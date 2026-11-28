import OMAStatements.S_oeis_a178984
open OMA.S_oeis_a178984
theorem OMA.solution : type_of% @OMA.S_oeis_a178984.main := fun H n hn => by
  have : n - 1 + 2 ≤ primeAt n := Nat.add_two_le_nth_prime _
  obtain ⟨k, hk⟩ : Odd (primeAt n) := (Nat.prime_nth_prime _).odd_of_ne_two (by omega : 2 < primeAt n).ne'
  obtain ⟨p, q, hp, hq, hs⟩ := H (primeAt n + 1) (by omega) ⟨k + 1, by omega⟩
  have : p ∈ candidates n := ⟨hp, by rwa [show primeAt n + 1 - p = q by omega]⟩
  exact ⟨Nat.sInf_mem ⟨p, this⟩, fun _ => Nat.sInf_le⟩
