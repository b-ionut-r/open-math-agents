import OMAReductions.R_Erdos101_erdos_101_R9_H2_R4_H3_R1
import Mathlib
namespace OMAProof79870H2
open EuclideanGeometry
open scoped Classical
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma few_small (V : Finset ℝ) (k : ℕ) (y : ℝ) :
    (V.filter (fun z => y < z ∧ (V.filter (fun v => y < v ∧ v < z)).card < k)).card ≤ k := by
  have key : ∀ z z' : ℝ, z ∈ V → y < z → z < z' →
      (V.filter (fun v => y < v ∧ v < z)).card < (V.filter (fun v => y < v ∧ v < z')).card := by
    intro z z' hzV hyz hlt
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨z, ?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.1, lt_trans hw.2.2 hlt⟩
    · simp only [Finset.mem_filter]; exact ⟨hzV, hyz, hlt⟩
    · simp
  have h := Finset.card_le_card_of_injOn
    (s := V.filter (fun z => y < z ∧ (V.filter (fun v => y < v ∧ v < z)).card < k))
    (t := Finset.range k) (fun z => (V.filter (fun v => y < v ∧ v < z)).card) ?_ ?_
  · simpa using h
  · intro z hz
    have := (Finset.mem_filter.mp hz).2.2
    simpa using this
  · intro z hz z' hz' he
    have hz1 := Finset.mem_filter.mp hz
    have hz1' := Finset.mem_filter.mp hz'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd he (ne_of_lt (key z z' hz1.1 hz1.2.1 hlt))
    · exact absurd he (ne_of_gt (key z' z hz1'.1 hz1'.2.1 hlt))

lemma pair_small {ι : Type*} (Q : Finset ι) (V : Finset ℝ) (lo hi : ι → ℝ) (k : ℕ)
    (hmem : ∀ q ∈ Q, lo q ∈ V ∧ hi q ∈ V ∧ lo q < hi q)
    (hinj : Set.InjOn (fun q => (lo q, hi q)) (Q : Set ι)) :
    (Q.filter (fun q => (V.filter (fun v => lo q < v ∧ v < hi q)).card < k)).card ≤ V.card * k := by
  calc _ ≤ ((V ×ˢ V).filter (fun yz : ℝ × ℝ => yz.1 < yz.2 ∧
          (V.filter (fun v => yz.1 < v ∧ v < yz.2)).card < k)).card := by
        apply Finset.card_le_card_of_injOn (fun q => (lo q, hi q))
        · intro q hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
          obtain ⟨a, b, c⟩ := hmem q hq1
          show (lo q, hi q) ∈ (V ×ˢ V).filter _
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a, b⟩, c, hq2⟩
        · exact hinj.mono (fun q hq => (Finset.mem_filter.mp hq).1)
    _ = ∑ y ∈ V, (V.filter (fun z => y < z ∧ (V.filter (fun v => y < v ∧ v < z)).card < k)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.card_filter]
    _ ≤ ∑ y ∈ V, k := Finset.sum_le_sum (fun y _ => few_small V k y)
    _ = V.card * k := by rw [Finset.sum_const, smul_eq_mul]

lemma sweep {ι : Type*} (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (hn : 12 ≤ ρ * n)
    (Q : Finset ι) (V : Finset ℝ) (hV : V.card ≤ n) (x0 x1 x2 x3 : ι → ℝ)
    (hmem : ∀ q ∈ Q, x0 q ∈ V ∧ x1 q ∈ V ∧ x2 q ∈ V ∧ x3 q ∈ V ∧
      x0 q < x1 q ∧ x1 q < x2 q ∧ x2 q < x3 q)
    (h01 : Set.InjOn (fun q => (x0 q, x1 q)) (Q : Set ι))
    (h12 : Set.InjOn (fun q => (x1 q, x2 q)) (Q : Set ι))
    (h23 : Set.InjOn (fun q => (x2 q, x3 q)) (Q : Set ι))
    (hQ : ρ * (n : ℝ) ^ 2 ≤ Q.card) :
    ∃ a b c : ℝ, ρ ^ 4 / 3456 * (n : ℝ) ^ 2 ≤
      ((Q.filter (fun q => x0 q < a ∧ a < x1 q ∧ x1 q < b ∧ b < x2 q ∧
        x2 q < c ∧ c < x3 q)).card : ℝ) := by
  classical
  have hnpos : (0 : ℝ) < n := by
    by_contra h; push_neg at h; nlinarith
  set k := ⌊ρ * n / 6⌋₊ with hk
  have hk1 : ρ * n / 12 ≤ (k : ℝ) := by
    have := Nat.lt_floor_add_one (ρ * n / 6)
    rw [← hk] at this; linarith
  have hk2 : (k : ℝ) ≤ ρ * n / 6 := Nat.floor_le (by positivity)
  let g0 := fun q => (V.filter (fun v => x0 q < v ∧ v < x1 q)).card
  let g1 := fun q => (V.filter (fun v => x1 q < v ∧ v < x2 q)).card
  let g2 := fun q => (V.filter (fun v => x2 q < v ∧ v < x3 q)).card
  let Qg := Q.filter (fun q => k ≤ g0 q ∧ k ≤ g1 q ∧ k ≤ g2 q)
  have hB0 : (Q.filter (fun q => g0 q < k)).card ≤ V.card * k :=
    pair_small Q V x0 x1 k (fun q hq => ⟨(hmem q hq).1, (hmem q hq).2.1, (hmem q hq).2.2.2.2.1⟩) h01
  have hB1 : (Q.filter (fun q => g1 q < k)).card ≤ V.card * k :=
    pair_small Q V x1 x2 k (fun q hq => ⟨(hmem q hq).2.1, (hmem q hq).2.2.1,
      (hmem q hq).2.2.2.2.2.1⟩) h12
  have hB2 : (Q.filter (fun q => g2 q < k)).card ≤ V.card * k :=
    pair_small Q V x2 x3 k (fun q hq => ⟨(hmem q hq).2.2.1, (hmem q hq).2.2.2.1,
      (hmem q hq).2.2.2.2.2.2⟩) h23
  have hcov : Q ⊆ Qg ∪ (Q.filter (fun q => g0 q < k)) ∪ (Q.filter (fun q => g1 q < k)) ∪
      (Q.filter (fun q => g2 q < k)) := by
    intro q hq
    simp only [Finset.mem_union, Finset.mem_filter, Qg]
    by_cases a : k ≤ g0 q
    · by_cases b : k ≤ g1 q
      · by_cases c : k ≤ g2 q
        · exact Or.inl (Or.inl (Or.inl ⟨hq, a, b, c⟩))
        · exact Or.inr ⟨hq, by omega⟩
      · exact Or.inl (Or.inr ⟨hq, by omega⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨hq, by omega⟩))
  have hcard : Q.card ≤ Qg.card + 3 * (V.card * k) := by
    have h := Finset.card_le_card hcov
    have u1 := Finset.card_union_le (Qg ∪ Q.filter (fun q => g0 q < k) ∪
      Q.filter (fun q => g1 q < k)) (Q.filter (fun q => g2 q < k))
    have u2 := Finset.card_union_le (Qg ∪ Q.filter (fun q => g0 q < k))
      (Q.filter (fun q => g1 q < k))
    have u3 := Finset.card_union_le Qg (Q.filter (fun q => g0 q < k))
    omega
  have hQg : ρ * (n : ℝ) ^ 2 / 2 ≤ (Qg.card : ℝ) := by
    have hc : (Q.card : ℝ) ≤ Qg.card + 3 * (V.card * k) := by exact_mod_cast hcard
    have hVk : (V.card : ℝ) * k ≤ n * (ρ * n / 6) :=
      mul_le_mul (by exact_mod_cast hV) hk2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  let P : ι → ℝ × ℝ × ℝ → Prop := fun q t => x0 q < t.1 ∧ t.1 < x1 q ∧ x1 q < t.2.1 ∧
    t.2.1 < x2 q ∧ x2 q < t.2.2 ∧ t.2.2 < x3 q
  have hsum : ∑ t ∈ V ×ˢ V ×ˢ V, (Qg.filter (fun q => P q t)).card =
      ∑ q ∈ Qg, ((V ×ˢ V ×ˢ V).filter (fun t => P q t)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : ∀ q ∈ Qg, k ^ 3 ≤ ((V ×ˢ V ×ˢ V).filter (fun t => P q t)).card := by
    intro q hq
    obtain ⟨-, a, b, c⟩ := Finset.mem_filter.mp hq
    have e : (V ×ˢ V ×ˢ V).filter (fun t => P q t) =
        (V.filter (fun v => x0 q < v ∧ v < x1 q)) ×ˢ (V.filter (fun v => x1 q < v ∧ v < x2 q)) ×ˢ
          (V.filter (fun v => x2 q < v ∧ v < x3 q)) := by
      ext ⟨t1, t2, t3⟩
      simp only [Finset.mem_filter, Finset.mem_product, P]
      tauto
    rw [e, Finset.card_product, Finset.card_product]
    calc k ^ 3 = k * (k * k) := by ring
      _ ≤ _ := Nat.mul_le_mul a (Nat.mul_le_mul b c)
  have hS : Qg.card * k ^ 3 ≤ ∑ t ∈ V ×ˢ V ×ˢ V, (Qg.filter (fun q => P q t)).card := by
    rw [hsum]
    calc Qg.card * k ^ 3 = ∑ q ∈ Qg, k ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hlow
  have hQpos : 0 < Q.card := by
    have : (0 : ℝ) < Q.card := lt_of_lt_of_le (by positivity) hQ
    exact_mod_cast this
  obtain ⟨q0, hq0⟩ := Finset.card_pos.mp hQpos
  have hVne : (V ×ˢ V ×ˢ V).Nonempty := ⟨(x0 q0, x0 q0, x0 q0), by
    simp only [Finset.mem_product]; exact ⟨(hmem q0 hq0).1, (hmem q0 hq0).1, (hmem q0 hq0).1⟩⟩
  have hVpos : (0 : ℝ) < V.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, (hmem q0 hq0).1⟩
  have hV3 : (V.card : ℝ) ^ 3 ≠ 0 := by positivity
  obtain ⟨t, -, hge⟩ := Finset.exists_le_of_sum_le hVne
    (f := fun _ => ((Qg.card : ℝ) * (k : ℝ) ^ 3) / (V.card : ℝ) ^ 3)
    (g := fun t => ((Qg.filter (fun q => P q t)).card : ℝ)) (by
      rw [Finset.sum_const, Finset.card_product, Finset.card_product, nsmul_eq_mul]
      have e : ((V.card * (V.card * V.card) : ℕ) : ℝ) *
          (((Qg.card : ℝ) * (k : ℝ) ^ 3) / (V.card : ℝ) ^ 3) = (Qg.card : ℝ) * (k : ℝ) ^ 3 := by
        push_cast
        rw [mul_div_assoc', div_eq_iff hV3]; ring
      rw [e]
      exact_mod_cast hS)
  refine ⟨t.1, t.2.1, t.2.2, ?_⟩
  have hsub : (Qg.filter (fun q => P q t)).card ≤ (Q.filter (fun q => x0 q < t.1 ∧ t.1 < x1 q ∧
      x1 q < t.2.1 ∧ t.2.1 < x2 q ∧ x2 q < t.2.2 ∧ t.2.2 < x3 q)).card := by
    apply Finset.card_le_card
    intro q hq
    simp only [Finset.mem_filter, Qg, P] at hq ⊢
    exact ⟨hq.1.1, hq.2⟩
  have h1 : ((Qg.card : ℝ) * (k : ℝ) ^ 3) / (V.card : ℝ) ^ 3 ≤
      ((Q.filter (fun q => x0 q < t.1 ∧ t.1 < x1 q ∧
      x1 q < t.2.1 ∧ t.2.1 < x2 q ∧ x2 q < t.2.2 ∧ t.2.2 < x3 q)).card : ℝ) :=
    le_trans hge (by exact_mod_cast hsub)
  have h2 : ρ ^ 4 / 3456 * (n : ℝ) ^ 2 ≤ ((Qg.card : ℝ) * (k : ℝ) ^ 3) / (V.card : ℝ) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    have hVn : (V.card : ℝ) ≤ n := by exact_mod_cast hV
    have hV3' : (V.card : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hVn 3
    have hk3 : (ρ * n / 12) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hk1 3
    calc ρ ^ 4 / 3456 * (n : ℝ) ^ 2 * (V.card : ℝ) ^ 3
        ≤ ρ ^ 4 / 3456 * (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := by gcongr
      _ = (ρ * n ^ 2 / 2) * (ρ * n / 12) ^ 3 := by ring
      _ ≤ Qg.card * k ^ 3 := mul_le_mul hQg hk3 (by positivity) (Nat.cast_nonneg _)
  linarith

theorem main : OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R1.H2 := by
  intro ε hε
  refine ⟨ε ^ 4 / 3456 / 2, by positivity, ⌈12 / ε⌉₊ + 1, ?_⟩
  intro P L hN hinjP hL hLcard
  classical
  let on : ℝ × ℝ → ℝ × ℝ → Prop := fun l p => p.2 = l.1 * p.1 + l.2
  let Al : ℝ × ℝ → Finset (ℝ × ℝ) := fun l => P.filter (fun p => p.2 = l.1 * p.1 + l.2)
  have hinjA : ∀ l, Set.InjOn Prod.fst ((Al l : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
    fun l p hp q hq he => hinjP (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 he
  have hAcard : ∀ l ∈ L, ((Al l).image Prod.fst).card = 4 := by
    intro l hl
    rw [Finset.card_image_of_injOn (hinjA l)]
    exact hL l hl
  let x : Fin 4 → ℝ × ℝ → ℝ := fun i l =>
    if hl : ((Al l).image Prod.fst).card = 4 then ((Al l).image Prod.fst).orderEmbOfFin hl i else 0
  have hx : ∀ l (hl : l ∈ L), ∀ i, x i l = ((Al l).image Prod.fst).orderEmbOfFin (hAcard l hl) i := by
    intro l hl i
    simp only [x, dif_pos (hAcard l hl)]
  have hxmem : ∀ l ∈ L, ∀ i, x i l ∈ (Al l).image Prod.fst := by
    intro l hl i; rw [hx l hl i]; exact Finset.orderEmbOfFin_mem _ _ _
  have hxlt : ∀ l ∈ L, ∀ i j : Fin 4, i < j → x i l < x j l := by
    intro l hl i j hij; rw [hx l hl, hx l hl]
    exact (Finset.orderEmbOfFin _ _).strictMono hij
  have hpair : ∀ i j : Fin 4, i < j →
      Set.InjOn (fun l => (x i l, x j l)) (L : Set (ℝ × ℝ)) := by
    intro i j hij l hl l' hl' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp (hxmem l hl i)
    obtain ⟨v, hv, hv'⟩ := Finset.mem_image.mp (hxmem l hl j)
    obtain ⟨u2, hu2, hu2'⟩ := Finset.mem_image.mp (hxmem l' hl' i)
    obtain ⟨v2, hv2, hv2'⟩ := Finset.mem_image.mp (hxmem l' hl' j)
    have huS := Finset.mem_filter.mp hu
    have hvS := Finset.mem_filter.mp hv
    have hu2S := Finset.mem_filter.mp hu2
    have hv2S := Finset.mem_filter.mp hv2
    have e1 : u = u2 := hinjP huS.1 hu2S.1 (by rw [hu', hu2', he.1])
    have e2 : v = v2 := hinjP hvS.1 hv2S.1 (by rw [hv', hv2', he.2])
    have huv : u.1 < v.1 := by
      have := hxlt l hl i j hij
      rw [← hu', ← hv'] at this; exact this
    subst e1; subst e2
    have k1 := huS.2; have k2 := hvS.2; have k3 := hu2S.2; have k4 := hv2S.2
    have hm : (l.1 - l'.1) * (u.1 - v.1) = 0 := by linear_combination k3 - k1 - k4 + k2
    have hm1 : l.1 = l'.1 := by
      have := (mul_eq_zero.mp hm).resolve_right (by linarith)
      linarith
    have hm2 : l.2 = l'.2 := by rw [hm1] at k1; linarith
    exact Prod.ext hm1 hm2
  have hn12 : 12 ≤ ε * (P.card : ℝ) := by
    have h1 : (12 / ε : ℝ) ≤ ⌈12 / ε⌉₊ := Nat.le_ceil _
    have h2 : ((⌈12 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ P.card := by exact_mod_cast hN
    push_cast at h2
    have : 12 / ε ≤ P.card := by linarith
    rwa [div_le_iff₀ hε, mul_comm] at this
  have hsubV : ∀ l ∈ L, ∀ i, x i l ∈ P.image Prod.fst := fun l hl i =>
    Finset.image_subset_image (Finset.filter_subset _ _) (hxmem l hl i)
  obtain ⟨a, b, c, habc⟩ := sweep ε hε P.card hn12 L (P.image Prod.fst) Finset.card_image_le
    (x 0) (x 1) (x 2) (x 3)
    (fun l hl => ⟨hsubV l hl 0, hsubV l hl 1, hsubV l hl 2, hsubV l hl 3,
      hxlt l hl 0 1 (by decide), hxlt l hl 1 2 (by decide), hxlt l hl 2 3 (by decide)⟩)
    (hpair 0 1 (by decide)) (hpair 1 2 (by decide)) (hpair 2 3 (by decide)) hLcard.le
  set D := L.filter (fun l => x 0 l < a ∧ a < x 1 l ∧ x 1 l < b ∧ b < x 2 l ∧ x 2 l < c ∧ c < x 3 l)
    with hD
  have hPpos : (0 : ℝ) < P.card := by
    by_contra hh; push_neg at hh; nlinarith
  let A0 := P.filter (fun p => p.1 < a)
  let A1 := P.filter (fun p => a < p.1 ∧ p.1 < b)
  let A2 := P.filter (fun p => b < p.1 ∧ p.1 < c)
  let A3 := P.filter (fun p => c < p.1)
  have hDsub : D ⊆ L.filter (fun l => ∀ i, ∃ p ∈ (![A0, A1, A2, A3] : Fin 4 → Finset (ℝ × ℝ)) i,
      p.2 = l.1 * p.1 + l.2) := by
    intro l hl
    obtain ⟨hlL, hsep⟩ := Finset.mem_filter.mp hl
    refine Finset.mem_filter.mpr ⟨hlL, fun i => ?_⟩
    have pt : ∀ k : Fin 4, ∃ p ∈ P, p.1 = x k l ∧ p.2 = l.1 * p.1 + l.2 := by
      intro k
      obtain ⟨p, hp, hp'⟩ := Finset.mem_image.mp (hxmem l hlL k)
      exact ⟨p, (Finset.mem_filter.mp hp).1, hp', (Finset.mem_filter.mp hp).2⟩
    fin_cases i
    · obtain ⟨p, hp, h1, h2⟩ := pt 0
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, by rw [h1]; exact hsep.1⟩, h2⟩
    · obtain ⟨p, hp, h1, h2⟩ := pt 1
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, by rw [h1]; exact ⟨hsep.2.1, hsep.2.2.1⟩⟩, h2⟩
    · obtain ⟨p, hp, h1, h2⟩ := pt 2
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, by rw [h1]; exact ⟨hsep.2.2.2.1, hsep.2.2.2.2.1⟩⟩, h2⟩
    · obtain ⟨p, hp, h1, h2⟩ := pt 3
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, by rw [h1]; exact hsep.2.2.2.2.2⟩, h2⟩
  have hDpos : 0 < D.card := by
    have : (0 : ℝ) < D.card := lt_of_lt_of_le (by positivity) habc
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hDpos
  have hmS := (Finset.mem_filter.mp hm).2
  have hab : a < b := lt_trans hmS.2.1 hmS.2.2.1
  have hbc : b < c := lt_trans hmS.2.2.2.1 hmS.2.2.2.2.1
  refine ⟨![A0, A1, A2, A3], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> exact Finset.filter_subset _ _
  · have m0 : ∀ p ∈ A0, p.1 < a := fun p hp => (Finset.mem_filter.mp hp).2
    have m1 : ∀ p ∈ A1, a < p.1 ∧ p.1 < b := fun p hp => (Finset.mem_filter.mp hp).2
    have m2 : ∀ p ∈ A2, b < p.1 ∧ p.1 < c := fun p hp => (Finset.mem_filter.mp hp).2
    have m3 : ∀ p ∈ A3, c < p.1 := fun p hp => (Finset.mem_filter.mp hp).2
    intro i j hij p hp q hq
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | skip
    · have h1 := m0 p hp; have h2 := m1 q hq; linarith
    · have h1 := m0 p hp; have h2 := m2 q hq; linarith
    · have h1 := m0 p hp; have h2 := m3 q hq; linarith
    · have h1 := m1 p hp; have h2 := m2 q hq; linarith
    · have h1 := m1 p hp; have h2 := m3 q hq; linarith
    · have h1 := m2 p hp; have h2 := m3 q hq; linarith
  · have h1 : (D.card : ℝ) ≤ (L.filter (fun l => ∀ i, ∃ p ∈ (![A0, A1, A2, A3] : Fin 4 → Finset (ℝ × ℝ)) i,
        p.2 = l.1 * p.1 + l.2)).card := Nat.cast_le.mpr (Finset.card_le_card hDsub)
    have h2 : ε ^ 4 / 3456 / 2 * (P.card : ℝ) ^ 2 < ε ^ 4 / 3456 * (P.card : ℝ) ^ 2 := by
      have : 0 < ε ^ 4 / 3456 * (P.card : ℝ) ^ 2 := mul_pos (by positivity) (pow_pos hPpos 2)
      linarith
    exact lt_of_lt_of_le h2 (le_trans habc h1)

end OMAProof79870H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R4_H3_R1.H2 := OMAProof79870H2.main
