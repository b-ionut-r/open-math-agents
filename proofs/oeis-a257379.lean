import OMAStatements.S_oeis_a257379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a257379.main := by
  intro n hn
  have he : 2 ∣ n * 2 ^ n := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) n
  have ht : 0 < n * 2 ^ n := by positivity
  simp only [mul_assoc]
  generalize n * 2 ^ n = t at *
  have hc := (Nat.coprime_self_sub_left ht).2 (Nat.coprime_one_left t)
  obtain ⟨p, hl, hp, h⟩ := Nat.forall_exists_prime_gt_and_modEq (t - 1) (q := 2 * t)
    (a := t - 1) (by positivity) ((hc.coprime_dvd_right he).mul_right hc)
  obtain ⟨m, hm⟩ := h.symm.dvd'
  refine ⟨2 * m + 1, odd_two_mul_add_one m, ?_⟩
  convert hp using 1
  ring_nf at hm ⊢
  generalize t * m = k at *
  omega
