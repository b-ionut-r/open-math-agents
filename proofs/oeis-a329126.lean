import OMAStatements.S_oeis_a329126
import Mathlib
open OMA.S_oeis_a329126
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329126.main) := fun h => by
  have t : 2 ∈ {m | 0 < m ∧ ∀ b ≥ 2, 2 ∣ Nat.ofDigits b (Nat.digits 10 m)} :=
    ⟨by decide, fun b _ => by rw [show Nat.digits 10 2 = [2] by decide, Nat.ofDigits_singleton]⟩
  have : a 2 = 2 := le_antisymm (Nat.sInf_le t)
    (le_csInf ⟨2, t⟩ fun m hm => Nat.le_of_dvd hm.1 (by simpa [Nat.ofDigits_digits] using hm.2 10 (by norm_num)))
  exact absurd (this ▸ h 2 (by decide)) (by decide)
