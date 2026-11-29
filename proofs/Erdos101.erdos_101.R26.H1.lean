import OMAReductions.R_Erdos101_erdos_101_R26
import Mathlib
namespace OMAProof93219H1
open EuclideanGeometry
open scoped Classical
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]
lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩

/-- A fibre bound: points of `S` on a four-point line. -/
lemma fib4 {α : Type*} {S : Finset ℝ²} (s : Finset α) (g : α → ℝ²)
    (L : AffineSubspace ℝ ℝ²)
    (hg : ∀ x ∈ s, g x ∈ S ∧ g x ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hinj : Set.InjOn g s) : s.card ≤ 4 := by
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  · rw [← l4_four (hg x hx).2.2]
    exact Finset.card_le_card_of_injOn g
      (fun y hy => Finset.mem_filter.mpr ⟨(hg y hy).1, (hg y hy).2.1⟩) hinj

lemma line_eq_of_two {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨a, -, b, -, -, he⟩ := l4_det hL
  rw [← he]
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [he]; exact hp) (by rw [he]; exact hq) hpq


lemma lm_apply (p q : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q t : ℝ²) i = p i + t * (q i - p i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma inter_exists (a a' b c : ℝ²)
    (h : (a' 0 - a 0) * (c 1 - b 1) - (a' 1 - a 1) * (c 0 - b 0) ≠ 0) :
    ∃ z, z ∈ line[ℝ, a, a'] ∧ z ∈ line[ℝ, b, c] := by
  set D := (a' 0 - a 0) * (c 1 - b 1) - (a' 1 - a 1) * (c 0 - b 0) with hD
  set s := ((b 0 - a 0) * (c 1 - b 1) - (b 1 - a 1) * (c 0 - b 0)) / D with hs
  set t := ((b 0 - a 0) * (a' 1 - a 1) - (b 1 - a 1) * (a' 0 - a 0)) / D with ht
  refine ⟨AffineMap.lineMap a a' s, AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_⟩
  have heq : (AffineMap.lineMap a a' s : ℝ²) = AffineMap.lineMap b c t := by
    apply r2_ext
    · rw [lm_apply, lm_apply, hs, ht]; field_simp; ring
    · rw [lm_apply, lm_apply, hs, ht]; field_simp; ring
  rw [heq]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

lemma par_mem (b c c' : ℝ²) (hbc : b ≠ c)
    (h : (c 0 - b 0) * (c' 1 - b 1) - (c 1 - b 1) * (c' 0 - b 0) = 0) :
    c' ∈ line[ℝ, b, c] := by
  by_cases h0 : c 0 - b 0 = 0
  · have h1 : c 1 - b 1 ≠ 0 := by
      intro h1; apply hbc; apply r2_ext <;> linarith
    have hc0 : c' 0 - b 0 = 0 := by
      have : (c 1 - b 1) * (c' 0 - b 0) = 0 := by rw [h0] at h; linarith
      exact (mul_eq_zero.mp this).resolve_left h1
    have : c' = AffineMap.lineMap b c ((c' 1 - b 1) / (c 1 - b 1)) := by
      apply r2_ext
      · rw [lm_apply]; rw [h0]; linarith
      · rw [lm_apply]; field_simp; ring
    rw [this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · have : c' = AffineMap.lineMap b c ((c' 0 - b 0) / (c 0 - b 0)) := by
      apply r2_ext
      · rw [lm_apply]; field_simp; ring
      · rw [lm_apply]; field_simp; linear_combination h
    rw [this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

lemma other_point {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (a : ℝ²) : ∃ a' ∈ S, a' ∈ L ∧ a' ≠ a := by
  have h4 := l4_four hL
  have : 0 < ((S.filter (fun p => p ∈ L)).erase a).card := by
    have := Finset.pred_card_le_card_erase (s := S.filter (fun p => p ∈ L)) (a := a); omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp this
  exact ⟨x, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1,
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2, Finset.ne_of_mem_erase hx⟩

theorem main : OMA.R_Erdos101_erdos_101_R26.H1 := by
  intro S B a b ha hb hab hB
  classical
  set Ba := B.filter (fun L => a ∈ L ∧ b ∉ L) with hBa
  set Bb := B.filter (fun M => b ∈ M ∧ a ∉ M) with hBb
  let good : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² → Prop :=
    fun lm => ∃ z, z ∈ lm.1 ∧ z ∈ lm.2 ∧ z ∉ S
  set E := (Ba ×ˢ Bb).filter good with hE
  let g : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² → ℝ² := fun lm =>
    if h : good lm then h.choose else 0
  have hg : ∀ lm ∈ E, g lm ∈ lm.1 ∧ g lm ∈ lm.2 ∧ g lm ∉ S := by
    intro lm hlm
    have h := (Finset.mem_filter.mp hlm).2
    simp only [g, dif_pos h]
    exact h.choose_spec
  have hmemBa : ∀ L ∈ Ba, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ a ∈ L ∧ b ∉ L :=
    fun L hL => ⟨hB L (Finset.mem_filter.mp hL).1, (Finset.mem_filter.mp hL).2⟩
  have hmemBb : ∀ M ∈ Bb, M ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ b ∈ M ∧ a ∉ M :=
    fun M hM => ⟨hB M (Finset.mem_filter.mp hM).1, (Finset.mem_filter.mp hM).2⟩
  -- bad partners of a fixed line
  have hbad : ∀ L ∈ Ba, (Bb.filter (fun M => ¬ good (L, M))).card ≤ 4 := by
    intro L hL
    obtain ⟨hL4, haL, hbL⟩ := hmemBa L hL
    set X := Bb.filter (fun M => ∃ q ∈ S, q ∈ L ∧ q ∈ M) with hX
    set Y := Bb.filter (fun M => ∀ z, z ∈ L → z ∉ M) with hY
    have hsub : Bb.filter (fun M => ¬ good (L, M)) ⊆ X ∪ Y := by
      intro M hM
      obtain ⟨hMb, hng⟩ := Finset.mem_filter.mp hM
      by_cases hz : ∃ z, z ∈ L ∧ z ∈ M
      · obtain ⟨z, hzL, hzM⟩ := hz
        have hzS : z ∈ S := by
          by_contra hzS; exact hng ⟨z, hzL, hzM, hzS⟩
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hMb, z, hzS, hzL, hzM⟩)
      · push_neg at hz
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hMb, hz⟩)
    have hXc : X.card ≤ 3 := by
      let q : AffineSubspace ℝ ℝ² → ℝ² := fun M =>
        if h : ∃ q ∈ S, q ∈ L ∧ q ∈ M then h.choose else 0
      have hq : ∀ M ∈ X, q M ∈ S ∧ q M ∈ L ∧ q M ∈ M := by
        intro M hM
        have h := (Finset.mem_filter.mp hM).2
        simp only [q, dif_pos h]
        exact h.choose_spec
      have h3 : ((S.filter (fun p => p ∈ L)).erase a).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, haL⟩), l4_four hL4]
      rw [← h3]
      refine Finset.card_le_card_of_injOn q ?_ ?_
      · intro M hM
        obtain ⟨h1, h2, h3⟩ := hq M hM
        have hne : q M ≠ a := by
          intro h; rw [h] at h3; exact (hmemBb M (Finset.mem_filter.mp hM).1).2.2 h3
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
      · intro M hM M' hM' h
        obtain ⟨-, h2, h3⟩ := hq M hM
        obtain ⟨-, -, h3'⟩ := hq M' hM'
        obtain ⟨hM4, hbM, -⟩ := hmemBb M (Finset.mem_filter.mp hM).1
        obtain ⟨hM4', hbM', -⟩ := hmemBb M' (Finset.mem_filter.mp hM').1
        have hbq : b ≠ q M := by intro h'; rw [← h'] at h2; exact hbL h2
        rw [← h] at h3'
        rw [← line_eq_of_two hM4 hbM h3 hbq, ← line_eq_of_two hM4' hbM' h3' hbq]
    have hYc : Y.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro M hM M' hM'
      obtain ⟨a', ha'S, ha'L, ha'a⟩ := other_point hL4 a
      have hLeq := line_eq_of_two hL4 haL ha'L ha'a.symm
      obtain ⟨hM4, hbM, -⟩ := hmemBb M (Finset.mem_filter.mp hM).1
      obtain ⟨hM4', hbM', -⟩ := hmemBb M' (Finset.mem_filter.mp hM').1
      obtain ⟨c, -, hcM, hcb⟩ := other_point hM4 b
      obtain ⟨c', -, hcM', hcb'⟩ := other_point hM4' b
      have hMeq := line_eq_of_two hM4 hbM hcM hcb.symm
      have hMeq' := line_eq_of_two hM4' hbM' hcM' hcb'.symm
      have hdisj := (Finset.mem_filter.mp hM).2
      have hdisj' := (Finset.mem_filter.mp hM').2
      have hp1 : (a' 0 - a 0) * (c 1 - b 1) - (a' 1 - a 1) * (c 0 - b 0) = 0 := by
        by_contra hne
        obtain ⟨z, hz1, hz2⟩ := inter_exists a a' b c hne
        rw [hLeq] at hz1; rw [hMeq] at hz2
        exact hdisj z hz1 hz2
      have hp2 : (a' 0 - a 0) * (c' 1 - b 1) - (a' 1 - a 1) * (c' 0 - b 0) = 0 := by
        by_contra hne
        obtain ⟨z, hz1, hz2⟩ := inter_exists a a' b c' hne
        rw [hLeq] at hz1; rw [hMeq'] at hz2
        exact hdisj' z hz1 hz2
      have hu : a' 0 - a 0 ≠ 0 ∨ a' 1 - a 1 ≠ 0 := by
        by_contra hh; push_neg at hh; apply ha'a; apply r2_ext <;> linarith
      have hcr : (c 0 - b 0) * (c' 1 - b 1) - (c 1 - b 1) * (c' 0 - b 0) = 0 := by
        rcases hu with hu | hu
        · have : (a' 0 - a 0) * ((c 0 - b 0) * (c' 1 - b 1) - (c 1 - b 1) * (c' 0 - b 0)) = 0 := by
            linear_combination (c 0 - b 0) * hp2 - (c' 0 - b 0) * hp1
          exact (mul_eq_zero.mp this).resolve_left hu
        · have : (a' 1 - a 1) * ((c 0 - b 0) * (c' 1 - b 1) - (c 1 - b 1) * (c' 0 - b 0)) = 0 := by
            linear_combination (c 1 - b 1) * hp2 - (c' 1 - b 1) * hp1
          exact (mul_eq_zero.mp this).resolve_left hu
      have hc'M : c' ∈ M := by rw [← hMeq]; exact par_mem b c c' hcb.symm hcr
      rw [← line_eq_of_two hM4 hbM hc'M hcb'.symm, ← hMeq']
    calc _ ≤ (X ∪ Y).card := Finset.card_le_card hsub
      _ ≤ X.card + Y.card := Finset.card_union_le _ _
      _ ≤ 4 := by omega
  refine ⟨E, g, Finset.filter_subset _ _, ?_, hg, ?_⟩
  · have hsplit : E.card + ((Ba ×ˢ Bb).filter (fun lm => ¬ good lm)).card = (Ba ×ˢ Bb).card :=
      Finset.card_filter_add_card_filter_not (s := Ba ×ˢ Bb) (p := good)
    have hbadc : ((Ba ×ˢ Bb).filter (fun lm => ¬ good lm)).card ≤ 4 * Ba.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Ba)
        (fun lm hlm => (Finset.mem_product.mp (Finset.mem_filter.mp hlm).1).1)]
      calc _ ≤ ∑ L ∈ Ba, 4 := Finset.sum_le_sum (fun L hL => ?_)
        _ = 4 * Ba.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      refine le_trans ?_ (hbad L hL)
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro lm hlm
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hlm
        obtain ⟨h1a, h1b⟩ := Finset.mem_filter.mp h1
        refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp h1a).2, ?_⟩
        have : (L, lm.2) = lm := Prod.ext h2.symm rfl
        rw [this]; exact h1b
      · intro lm hlm lm' hlm' h
        exact Prod.ext ((Finset.mem_filter.mp hlm).2.trans (Finset.mem_filter.mp hlm').2.symm) h
    rw [← Finset.card_product]
    omega
  · intro lm hlm lm' hlm' h
    obtain ⟨z1, z2, zS⟩ := hg lm hlm
    obtain ⟨z1', z2', -⟩ := hg lm' hlm'
    rw [← h] at z1' z2'
    have hP := Finset.mem_product.mp (Finset.mem_filter.mp hlm).1
    have hP' := Finset.mem_product.mp (Finset.mem_filter.mp hlm').1
    obtain ⟨hL4, haL, -⟩ := hmemBa _ hP.1
    obtain ⟨hL4', haL', -⟩ := hmemBa _ hP'.1
    obtain ⟨hM4, hbM, -⟩ := hmemBb _ hP.2
    obtain ⟨hM4', hbM', -⟩ := hmemBb _ hP'.2
    have hza : a ≠ g lm := fun h' => zS (h' ▸ ha)
    have hzb : b ≠ g lm := fun h' => zS (h' ▸ hb)
    apply Prod.ext
    · rw [← line_eq_of_two hL4 haL z1 hza, ← line_eq_of_two hL4' haL' z1' hza]
    · rw [← line_eq_of_two hM4 hbM z2 hzb, ← line_eq_of_two hM4' hbM' z2' hzb]

end OMAProof93219H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R26.H1 := OMAProof93219H1.main
