import OMAStatements.S_mo_429559

theorem OMA.solution : type_of% @OMA.S_mo_429559.main := fun F E _ _ _ a b h => by
  set K := IntermediateField.adjoin F ({a, b} : Set E)
  have : Algebra.FiniteType F K := by
    change Algebra.FiniteType F K.toSubalgebra
    exact h ▸ Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)
  have := finite_of_finite_type_of_isJacobsonRing F K
  have (x : K) : IsAlgebraic F (x : E) := (Algebra.IsIntegral.isIntegral x).isAlgebraic.algHom K.val
  exact ⟨this ⟨a, IntermediateField.subset_adjoin F _ (by simp)⟩,
    this ⟨b, IntermediateField.subset_adjoin F _ (by simp)⟩⟩
