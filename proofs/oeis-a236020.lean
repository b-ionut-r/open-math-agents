import OMAStatements.S_oeis_a236020
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a236020.main) := fun h => by
  have := h 14 15 (by norm_num) (by norm_num) (by
    rw [OMA.S_oeis_a236020.kVal, OMA.S_oeis_a236020.kVal, show ∑ d ∈ (14 : ℕ).divisors, d = ∑ d ∈ (15 : ℕ).divisors, d by
      decide +kernel, show (14 : ℕ).divisors.card = (15 : ℕ).divisors.card by decide +kernel])
  omega
