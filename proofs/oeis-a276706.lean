import OMAStatements.S_oeis_a276706
import Mathlib
open OMA.S_oeis_a276706
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a276706.main) := fun ⟨h, _⟩ => by
  have e (k m) (hm : IsRecord m) (hc : Nat.count IsRecord m = k) : Nat.nth IsRecord k = m := hc ▸ Nat.nth_count hm
  have := h 5 (by norm_num)
  simp only [a] at this
  rw [e 4 6 (by decide) (by decide), e 3 5 (by decide) (by decide), e 2 4 (by decide) (by decide),
    e 1 2 (by decide) (by decide)] at this
  norm_num at this
