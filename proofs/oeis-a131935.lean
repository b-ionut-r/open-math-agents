import OMAStatements.S_oeis_a131935
import Mathlib

open OMA.S_oeis_a131935 in
theorem OMA.solution : type_of% @OMA.S_oeis_a131935.main := by
  have r (m : ℕ) : a (m + 5) + a (m + 2) + a (m + 1) = a (m + 4) + 3 * a (m + 3) := by
    simp only [a, state]
    obtain ⟨_ | _, w, x, y, z⟩ := state m <;> simp [advance, oddToEven, evenToOdd, Endpoints.total] <;> omega
  refine ⟨fun n hn => ?_, fun n => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact r m
  · rcases n with _ | _ | _ | _ | _ | k <;> try rfl
    have := r k
    simp [productCoeff, numeratorCoeff, add_assoc]
    omega
