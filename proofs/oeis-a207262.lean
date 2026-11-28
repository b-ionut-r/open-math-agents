import OMAStatements.S_oeis_a207262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a207262.main := by
  intro t
  have f : (2 * (2 * t + 1)).divisors.filter (fun d => ¬ 2 ∣ d) = (2 * t + 1).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨⟨h, _⟩, h2⟩ => ⟨(Nat.prime_two.coprime_iff_not_dvd.2 h2).symm.dvd_of_dvd_mul_left h, by omega⟩,
      fun ⟨h, _⟩ => ⟨⟨h.mul_left 2, by omega⟩, fun h2 => by have := h2.trans h; omega⟩⟩
  have h (e : ℕ) : ∑ d ∈ (2 * (2 * t + 1)).divisors, d ^ e =
      (2 ^ e + 1) * ∑ d ∈ (2 * (2 * t + 1)).divisors.filter (fun d => ¬ 2 ∣ d), d ^ e := by
    rw [f, ← ArithmeticFunction.sigma_apply, ← ArithmeticFunction.sigma_apply, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by simp)]
    simp [ArithmeticFunction.sigma_apply, Nat.prime_two.divisors, add_comm]
  have := h (4 * t + 2)
  rw [show 2 * (2 * t + 1) = 4 * t + 2 by ring] at this
  exact this
