import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R1
import Mathlib
namespace OMAProof99290H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R1.H1 := by
  intro P E _ _ V F inc _ d h
  have key : ∀ W : Finset P, W ⊆ V → ∀ G ⊆ F, (∀ p ∈ V, p ∉ W → ∀ L ∈ G, ¬ inc p L) →
      W.card * d < G.card →
      ∃ G ⊆ F, G.Nonempty ∧ ∀ p ∈ V, (∃ L ∈ G, inc p L) → d < (G.filter (inc p)).card := by
    intro W
    induction W using Finset.strongInduction with
    | H W ih =>
    intro hWV G hGF hout hlt
    by_cases hlow : ∃ p ∈ W, (G.filter (inc p)).card ≤ d
    · obtain ⟨p, hpW, hp⟩ := hlow
      have hsplit := Finset.card_filter_add_card_filter_not (s := G) (inc p)
      have hcW := Finset.card_erase_add_one hpW
      refine ih (W.erase p) (Finset.erase_ssubset hpW) ((Finset.erase_subset p W).trans hWV)
        (G.filter (fun L => ¬ inc p L)) ((Finset.filter_subset _ _).trans hGF) ?_ ?_
      · intro x hxV hxW L hL
        obtain ⟨hLG, hxL⟩ := Finset.mem_filter.mp hL
        by_cases hxp : x = p
        · rw [hxp]; exact hxL
        · exact hout x hxV (fun h => hxW (Finset.mem_erase.mpr ⟨hxp, h⟩)) L hLG
      · have e1 : W.card * d = (W.erase p).card * d + d := by rw [← hcW]; ring
        linarith
    · push Not at hlow
      refine ⟨G, hGF, Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlt), ?_⟩
      rintro p hpV ⟨L, hLG, hpL⟩
      by_cases hpW : p ∈ W
      · exact hlow p hpW
      · exact absurd hpL (hout p hpV hpW L hLG)
  exact key V (subset_refl _) F (subset_refl _) (fun p hp hpn => absurd hp hpn) h

end OMAProof99290H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R1.H1 := OMAProof99290H1.main
