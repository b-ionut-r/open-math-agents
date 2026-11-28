import OMAStatements.S_oeis_a316316
import Mathlib
open OMA.S_oeis_a316316
theorem OMA.solution : type_of% @OMA.S_oeis_a316316.main := by
  let g (w : Window) : Window := ⟨w.a + 40, w.b + 40, w.c + 40, w.d + 40, w.e + 40, w.f + 40⟩
  have h (k) : window (k + 12) = g (window k) := by
    induction k with
    | zero => rfl
    | succ k ih => show step _ = g (step _); rw [ih]; simp [g, step]; ring
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact congrArg Window.a (h k)
