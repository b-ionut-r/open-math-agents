import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1
import Mathlib
namespace OMAProof97003H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1.H1 := by
  intro A B' W c C n hn hW hB hc
  classical
  have hA : 0 < A.card := by
    by_contra h0
    have : A.card = 0 := by omega
    rw [this, mul_zero] at hc; omega
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hA
  have hBne : B'.Nonempty := by
    have h4 := (hW u0 hu0).2
    have hc4 : 0 < (W u0).card := by omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hc4
    exact ⟨b, (hW u0 hu0).1 hb⟩
  let deg : ℝ² → ℕ := fun a => (A.filter (fun u => a ∈ W u)).card
  have hsum : ∑ a ∈ B', deg a = 4 * A.card := by
    simp only [deg, Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.card_eq_sum_ones A, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [← Finset.card_filter, mul_one, ← (hW u hu).2]
    congr 1
    ext a
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => (hW u hu).1 h
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image B' deg hBne
  have h1 : 4 * A.card ≤ B'.card * deg a := by
    rw [← hsum]
    calc ∑ x ∈ B', deg x ≤ ∑ _x ∈ B', deg a := Finset.sum_le_sum hmax
      _ = B'.card * deg a := by rw [Finset.sum_const, smul_eq_mul]
  refine ⟨a, ha, ?_⟩
  set d := deg a
  have e1 : (12 * n) ^ 2 ≤ (c * A.card) ^ 2 := Nat.pow_le_pow_left hc 2
  have e2 : (4 * A.card) ^ 2 ≤ (B'.card * d) ^ 2 := Nat.pow_le_pow_left h1 2
  have key : 2304 * n * n ≤ c ^ 2 * C * d ^ 2 * n := calc
    2304 * n * n = 16 * (12 * n) ^ 2 := by ring
    _ ≤ 16 * (c * A.card) ^ 2 := Nat.mul_le_mul_left _ e1
    _ = c ^ 2 * (4 * A.card) ^ 2 := by ring
    _ ≤ c ^ 2 * (B'.card * d) ^ 2 := Nat.mul_le_mul_left _ e2
    _ = c ^ 2 * d ^ 2 * B'.card ^ 2 := by ring
    _ ≤ c ^ 2 * d ^ 2 * (C * n) := Nat.mul_le_mul_left _ hB
    _ = c ^ 2 * C * d ^ 2 * n := by ring
  exact Nat.le_of_mul_le_mul_right key hn

end OMAProof97003H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1.H1 := OMAProof97003H1.main
