import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R1_H1_R1
import Mathlib
namespace OMAProof82094H2
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1_H1_R1.H2 := by
  intro A E _ _ x B hB
  have hsub : B ⊆ ((Finset.univ : Finset E) ×ˢ (Finset.univ : Finset (Fin 4)) ×ˢ
      (Finset.univ : Finset A)).image (fun t => Function.update (x t.1) t.2.1 t.2.2) := by
    intro q hq
    obtain ⟨e, i, he⟩ := hB q hq
    refine Finset.mem_image.mpr ⟨(e, i, q i), by simp, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, he j hj]
  calc B.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = 4 * Fintype.card E * Fintype.card A := by
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
        Finset.card_univ, Fintype.card_fin]
      ring

end OMAProof82094H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1_H1_R1.H2 := OMAProof82094H2.main
