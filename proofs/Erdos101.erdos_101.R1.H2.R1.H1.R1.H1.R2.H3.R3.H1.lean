import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R3
import Mathlib
namespace OMAProof83195H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R3.H1 := by
  intro δ hδ n hn S T' hT
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < T'.card := lt_of_lt_of_le (by positivity) hT
  have hne : T'.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  refine ⟨hne, ?_⟩
  obtain ⟨t, -⟩ := hne
  exact Finset.card_pos.mpr ⟨t.1.1, t.1.2⟩

end OMAProof83195H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R3.H1 := OMAProof83195H1.main
