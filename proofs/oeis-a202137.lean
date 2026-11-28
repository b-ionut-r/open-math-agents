import OMAStatements.S_oeis_a202137
open OMA.S_oeis_a202137

theorem OMA.solution : type_of% @OMA.S_oeis_a202137.main := fun L => by
  set M := ∏ j ∈ Finset.range L, (24 * j + 25)
  refine ⟨6 * M ^ 2 + 1, fun i hi => ?_⟩
  have hd : 24 * i + 25 ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hi)
  have : 24 * i + 25 ≤ M := Nat.le_of_dvd (Finset.prod_pos fun j _ => by omega) hd
  rw [IsTerm, show 24 * (6 * M ^ 2 + 1 + i) + 1 = 12 * M * (12 * M) + (24 * i + 25) by ring]
  refine ⟨fun ⟨r, hr⟩ => ?_, Nat.not_prime_of_dvd_of_lt (dvd_add ((hd.mul_left 12).mul_left _) dvd_rfl)
    (by omega) (by nlinarith)⟩
  rcases le_or_gt r (12 * M) with h | h
  · nlinarith [Nat.mul_le_mul h h]
  · nlinarith [Nat.mul_le_mul (h : 12 * M + 1 ≤ r) h]
