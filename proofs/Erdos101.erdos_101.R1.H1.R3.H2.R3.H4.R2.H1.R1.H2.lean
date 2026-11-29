import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H1_R1
import Mathlib
namespace OMAProof75463H2
open EuclideanGeometry
open scoped Classical
lemma prune_light {α β : Type*} [DecidableEq β] (W : Finset α) (f : α → β)
    (h3 : ∀ L ∈ W.image f, (W.filter (fun p => f p = L)).card ≤ 3)
    (h2 : W.card ≤ 2 * (W.image f).card) :
    W.card ≤ 4 * (W.filter (fun p => (W.filter (fun r => f r = f p)).card ≤ 2)).card := by
  set W' := W.filter (fun p => (W.filter (fun r => f r = f p)).card ≤ 2) with hW'
  have hW : W.card = ∑ L ∈ W.image f, (W.filter (fun p => f p = L)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem f hp)
  have hWW : W'.card = ∑ L ∈ W.image f, (W'.filter (fun p => f p = L)).card :=
    Finset.card_eq_sum_card_fiberwise
      (fun p hp => Finset.mem_image_of_mem f (Finset.mem_filter.mp hp).1)
  have hper : ∀ L ∈ W.image f, 6 ≤ 4 * (W'.filter (fun p => f p = L)).card +
      2 * (W.filter (fun p => f p = L)).card := by
    intro L hL
    have hx3 := h3 L hL
    have hx1 : 1 ≤ (W.filter (fun p => f p = L)).card := by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hL
      exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
    have he : W'.filter (fun p => f p = L) =
        if (W.filter (fun p => f p = L)).card ≤ 2 then W.filter (fun p => f p = L) else ∅ := by
      ext p
      split_ifs with h
      · simp only [hW', Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact h⟩, h2⟩
      · simp only [hW', Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨h1, h4⟩ h2
        rw [h2] at h4
        exact h h4
    rw [he]
    split_ifs with h
    · omega
    · rw [Finset.card_empty]; omega
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← hW, ← hWW] at hsum
  omega

theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H1_R1.H2 := by
  intro W q P h3 h2 W'
  refine ⟨prune_light W (fun p => line[ℝ, q, p]) h3 h2, ?_⟩
  intro L hL
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hL
  have hp2 := (Finset.mem_filter.mp hp).2
  refine le_trans (Finset.card_le_card ?_) hp2
  intro r hr
  obtain ⟨hrW', hrL⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hrW').1, hrL⟩

end OMAProof75463H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H1_R1.H2 := OMAProof75463H2.main
