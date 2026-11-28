import OMAReductions.R_Erdos661_erdos_661_R1

-- Step Erdos661.erdos_661.R1.H2: hypothesis H2 of reduction Erdos661.erdos_661.R1
-- Credit: @b-ionut-r

open scoped MatrixOrder in
theorem OMA.solution : OMA.R_Erdos661_erdos_661_R1.H2 := by
  intro m G hG hr
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg
  simp only [Matrix.star_eq_conjTranspose] at hr ⊢
  rw [Matrix.rank_conjTranspose_mul_self] at hr
  let e := (WithLp.linearEquiv 2 ℝ (Fin m ⊕ Fin m → ℝ)).symm
  let W := Submodule.span ℝ (Set.range fun i => e (B.col i))
  have hW : Module.finrank ℝ W ≤ 2 := by
    have : W = (Submodule.span ℝ (Set.range B.col)).map e.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [this, LinearEquiv.finrank_map_eq, ← Matrix.rank_eq_finrank_span_cols]
    exact hr
  have iso (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (hV : Module.finrank ℝ V ≤ 2) : Nonempty (V →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    set b := stdOrthonormalBasis ℝ V
    refine ⟨(b.toBasis.constr ℝ fun s => EuclideanSpace.single (Fin.castLE hV s) (1 : ℝ)).isometryOfOrthonormal
      (v := b.toBasis) (by rw [b.coe_toBasis]; exact b.orthonormal) ?_⟩
    convert EuclideanSpace.orthonormal_single.comp _ (Fin.castLE_injective hV) using 1
    ext s : 1
    simp
  obtain ⟨L⟩ := iso W hW
  refine ⟨fun i => L ⟨e (B.col i), Submodule.subset_span ⟨i, rfl⟩⟩, fun i j => ?_⟩
  rw [L.dist_map, Subtype.dist_eq, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [e, WithLp.linearEquiv_symm_apply, PiLp.toLp_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_trivial, Matrix.col_apply, Real.dist_eq, sq_abs]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by simp [WithLp.addEquiv]; ring
