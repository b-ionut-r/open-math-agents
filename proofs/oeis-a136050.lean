import OMAStatements.S_oeis_a136050
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a136050.main := by
  intro p hp hp2 h3
  have h1 : ¬ 3 ∣ p := fun d => by have := hp.eq_one_or_self_of_dvd 3 d; omega
  have h2 : ¬ 3 ∣ p + 2 := fun d => by
    have := hp2.eq_one_or_self_of_dvd 3 d; have := hp.two_le; omega
  obtain ⟨k, rfl⟩ : ∃ k, p = 3 * k + 2 := ⟨p / 3, by omega⟩
  have e : (3 * k + 2) * (3 * k + 2 + 2) = 9 * (k * k + 2 * k) + 8 := by ring
  have : _ % 9 = _ % 9 := Nat.modEq_nine_digits_sum ((3 * k + 2) * (3 * k + 2 + 2))
  unfold OMA.S_oeis_a136050.term
  rw [e] at this ⊢
  omega
