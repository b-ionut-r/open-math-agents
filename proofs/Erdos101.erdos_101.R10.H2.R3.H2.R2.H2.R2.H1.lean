import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2
import Mathlib
namespace OMAProof105182H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2.H1 := by
  intro U D hU hcap hD t cut hmono hcut
  classical
  have c02 : cut 0 < cut 2 := hmono (by decide)
  have stereo : ∀ u ∈ U, ∀ v ∈ U, u 0 * (1 - v 2) = v 0 * (1 - u 2) →
      u 1 * (1 - v 2) = v 1 * (1 - u 2) → u = v := by
    intro u hu v hv hx hy
    obtain ⟨S1, hu2⟩ := hU u hu
    obtain ⟨S2, hv2⟩ := hU v hv
    have ha : 0 < 1 - u 2 := by linarith
    have hb : 0 < 1 - v 2 := by linarith
    have key : 2 * (1 - u 2) * (1 - v 2) * ((1 - v 2) - (1 - u 2)) = 0 := by
      linear_combination (u 0 * (1 - v 2) + v 0 * (1 - u 2)) * hx +
        (u 1 * (1 - v 2) + v 1 * (1 - u 2)) * hy - (1 - v 2) ^ 2 * S1 + (1 - u 2) ^ 2 * S2
    have hab : 1 - v 2 = 1 - u 2 := by
      have hpos : 2 * (1 - u 2) * (1 - v 2) ≠ 0 := by positivity
      have := (mul_eq_zero.mp key).resolve_left hpos
      linarith
    have e2 : u 2 = v 2 := by linarith
    rw [hab] at hx hy
    have e0 : u 0 = v 0 := mul_right_cancel₀ ha.ne' hx
    have e1 : u 1 = v 1 := mul_right_cancel₀ ha.ne' hy
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  have ex : ∀ n ∈ D, ∃ e : (Fin 3 → ℝ) × (Fin 3 → ℝ), e.1 ∈ U ∧ e.2 ∈ U ∧
      (e.1 0 + t * e.1 1) / (1 - e.1 2) < cut 0 ∧ cut 2 ≤ (e.2 0 + t * e.2 1) / (1 - e.2 2) ∧
      n 0 * e.1 0 + n 1 * e.1 1 + n 2 * (1 - e.1 2) = 0 ∧
      n 0 * e.2 0 + n 1 * e.2 1 + n 2 * (1 - e.2 2) = 0 := by
    intro n hn
    have c0 := hcut n hn 0
    have c2 := hcut n hn 2
    have c4 := (hD n hn).2
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (U.filter (fun u =>
      n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧ (u 0 + t * u 1) / (1 - u 2) < cut 0)).card by
        rw [c0]; norm_num)
    obtain ⟨b, hb, hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (U.filter (fun u =>
      n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧ (u 0 + t * u 1) / (1 - u 2) < cut 2)).card <
      (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card by
        rw [c2, c4]; norm_num)
    obtain ⟨haU, hapl, hah⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbU, hbpl⟩ := Finset.mem_filter.mp hb
    have hbh : cut 2 ≤ (b 0 + t * b 1) / (1 - b 2) := by
      by_contra hc
      exact hb' (Finset.mem_filter.mpr ⟨hbU, hbpl, not_le.mp hc⟩)
    exact ⟨(a, b), haU, hbU, hah, hbh, hapl, hbpl⟩
  rcases D.eq_empty_or_nonempty with hD0 | -
  · exact ⟨∅, Finset.empty_subset _, by simp [hD0], by simp⟩
  choose! g hg1 hg2 hglo hghi hgp1 hgp2 using ex
  refine ⟨D.image g, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_product.mpr ⟨hg1 n hn, hg2 n hn⟩
  · rw [Finset.card_image_of_injOn]
    intro n hn n' hn' hgg
    have hn2 := Finset.mem_coe.mp hn
    have hn2' := Finset.mem_coe.mp hn'
    set a := (g n).1 with hadef
    set b := (g n).2 with hbdef
    have pa := hgp1 n hn2
    have pb := hgp2 n hn2
    have pa' := hgp1 n' hn2'
    have pb' := hgp2 n' hn2'
    rw [← hgg] at pa' pb'
    have hab : a ≠ b := by
      intro h
      have h1 := hglo n hn2
      have h2 := hghi n hn2
      rw [← hadef, h] at h1
      linarith
    have haU := hg1 n hn2
    have hbU := hg2 n hn2
    have hpw : 0 < 1 - a 2 := by linarith [(hU a haU).2]
    have hqw : 0 < 1 - b 2 := by linarith [(hU b hbU).2]
    have L1 : n 0 * (a 0 * (1 - b 2) - b 0 * (1 - a 2)) + n 1 * (a 1 * (1 - b 2) - b 1 * (1 - a 2)) = 0 := by
      linear_combination (1 - b 2) * pa - (1 - a 2) * pb
    have L2 : n' 0 * (a 0 * (1 - b 2) - b 0 * (1 - a 2)) + n' 1 * (a 1 * (1 - b 2) - b 1 * (1 - a 2)) = 0 := by
      linear_combination (1 - b 2) * pa' - (1 - a 2) * pb'
    have hdet : n 0 * n' 1 - n 1 * n' 0 = 0 := by
      by_contra hne
      apply hab
      apply stereo a haU b hbU
      · have : (n 0 * n' 1 - n 1 * n' 0) * (a 0 * (1 - b 2) - b 0 * (1 - a 2)) = 0 := by
          linear_combination n' 1 * L1 - n 1 * L2
        have := (mul_eq_zero.mp this).resolve_left hne
        linarith
      · have : (n 0 * n' 1 - n 1 * n' 0) * (a 1 * (1 - b 2) - b 1 * (1 - a 2)) = 0 := by
          linear_combination n 0 * L2 - n' 0 * L1
        have := (mul_eq_zero.mp this).resolve_left hne
        linarith
    obtain ⟨⟨N1, s1⟩, -⟩ := hD n hn2
    obtain ⟨⟨N2, s2⟩, -⟩ := hD n' hn2'
    have hdot : (n 0 * n' 0 + n 1 * n' 1) * (n 0 * n' 0 + n 1 * n' 1) = 1 := by
      linear_combination (n' 0 ^ 2 + n' 1 ^ 2) * N1 + N2 - (n 0 * n' 1 - n 1 * n' 0) * hdet
    have e01 : n 0 = n' 0 ∧ n 1 = n' 1 := by
      rcases mul_self_eq_one_iff.mp hdot with hd | hd
      · have hs : (n 0 - n' 0) ^ 2 + (n 1 - n' 1) ^ 2 = 0 := by
          linear_combination N1 + N2 - 2 * hd
        obtain ⟨q0, q1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hs
        have r0 := (pow_eq_zero_iff two_ne_zero).mp q0
        have r1 := (pow_eq_zero_iff two_ne_zero).mp q1
        exact ⟨by linarith only [r0], by linarith only [r1]⟩
      · exfalso
        have hs : (n 0 + n' 0) ^ 2 + (n 1 + n' 1) ^ 2 = 0 := by
          linear_combination N1 + N2 + 2 * hd
        obtain ⟨q0, q1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hs
        have z0 := (pow_eq_zero_iff two_ne_zero).mp q0
        have z1 := (pow_eq_zero_iff two_ne_zero).mp q1
        rcases s1 with h1 | ⟨h1, h1'⟩ <;> rcases s2 with h2 | ⟨h2, h2'⟩
        · linarith only [h1, h2, z0]
        · linarith only [h1, h2, z0]
        · linarith only [h1, h2, z0]
        · linarith only [h1', h2', z1]
    obtain ⟨e0, e1⟩ := e01
    have e2 : n 2 = n' 2 := by
      have : (n 2 - n' 2) * (1 - a 2) = 0 := by
        linear_combination pa - pa' - (a 0) * e0 - (a 1) * e1
      have := (mul_eq_zero.mp this).resolve_right hpw.ne'
      linarith
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  · intro e he
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
    exact ⟨n, hn, hglo n hn, hghi n hn, hgp1 n hn, hgp2 n hn⟩

end OMAProof105182H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2.H1 := OMAProof105182H1.main
