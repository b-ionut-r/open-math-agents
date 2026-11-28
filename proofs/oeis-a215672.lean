import OMAStatements.S_oeis_a215672
import Mathlib

open OMA.S_oeis_a215672

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a215672.main) := by
  intro h
  have hF : (617093 : ℕ).primeFactors = {43, 113, 127} := by decide +kernel
  obtain ⟨q, hq, r, hr⟩ := h 617093 ⟨by decide, by norm_num, by decide +kernel⟩ (by rw [hF]; decide)
  simp only [hF, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> omega
