import OMAStatements.S_oeis_a034917
import Mathlib
open OMA.S_oeis_a034917
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a034917.main) := fun h => by
  have hM : Adm 2 !![0, 1; 1, 0] := by constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide
  have hl : ∀ d ∈ {d : ℤ | ∃ N, Adm 2 N ∧ N.det = d}, -1 ≤ d := by
    rintro _ ⟨N, ⟨h1, h2⟩, rfl⟩
    have : N 0 0 = N 1 1 := h1 0 0
    rw [Matrix.det_fin_two, ← this]
    rcases h2 0 1 with a | a | a <;> rcases h2 1 0 with b | b | b <;> rw [a, b] <;> nlinarith [sq_nonneg (N 0 0)]
  exact h.1 2 (by norm_num) _ hM (by
    rw [a, le_antisymm (csInf_le ⟨-1, hl⟩ ⟨_, hM, rfl⟩) (le_csInf ⟨_, _, hM, rfl⟩ hl)]
    simp [Matrix.det_fin_two]) 0 0 rfl
