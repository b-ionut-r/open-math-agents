import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R1
import Mathlib

namespace OMAR6LogAux

theorem two_mul_le (e : ℕ) (he : 1 ≤ e) : 2 * e ≤ 2 ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0; norm_num
    · have := ih h0
      rw [pow_succ]; omega

theorem exp_lin (K d : ℕ) (hd : 2 * K + 1 ≤ d) : K * (d + 1) ≤ 2 ^ d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = K + e := ⟨d - K, by omega⟩
  have h1 : K ≤ 2 ^ K := (Nat.lt_two_pow_self).le
  have h2 : 2 * e ≤ 2 ^ e := two_mul_le e (by omega)
  calc K * (K + e + 1) ≤ 2 ^ K * (2 * e) := Nat.mul_le_mul h1 (by omega)
    _ ≤ 2 ^ K * 2 ^ e := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (K + e) := (pow_add _ _ _).symm

end OMAR6LogAux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R1.H1 := by
  intro k M
  refine ⟨4 * (2 * (2 * (k + 1) * (M + 18)) + 1) + 1, by omega, fun p T hp hT => ?_⟩
  have hT0 : T ≠ 0 := by
    have : 0 < p ^ (4 * (2 * (2 * (k + 1) * (M + 18)) + 1) + 1) := by positivity
    omega
  have hL : 4 * (2 * (2 * (k + 1) * (M + 18)) + 1) + 1 ≤ Nat.log p T :=
    Nat.le_log_of_pow_le (by omega) hT
  have hTL : T < p ^ (Nat.log p T).succ := Nat.lt_pow_succ_log_self (by omega) T
  refine ⟨(Nat.log p T - 1) / 4, ?_, ?_⟩
  · exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.pow_log_le_self p hT0)
  · have hT5 : T < p ^ (4 * ((Nat.log p T - 1) / 4) + 5) :=
      lt_of_lt_of_le hTL (Nat.pow_le_pow_right (by omega) (by omega))
    have hdd : 2 * (2 * (k + 1) * (M + 18)) + 1 ≤ (Nat.log p T - 1) / 4 := by omega
    generalize (Nat.log p T - 1) / 4 = d at hT5 hdd ⊢
    have hlp : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by norm_num) (by simpa using hp)
    have hp2 : p < 2 ^ (Nat.log 2 p).succ := Nat.lt_pow_succ_log_self (by norm_num) p
    generalize Nat.log 2 p = lp at hlp hp2 ⊢
    have hlog : Nat.log 2 (M * T) ≤ lp * (M + 8 * d + 10) := by
      rcases Nat.eq_zero_or_pos M with hM | hM
      · simp [hM]
      have h1 : p ^ (4 * d + 5) < (2 ^ (lp + 1)) ^ (4 * d + 5) :=
        Nat.pow_lt_pow_left hp2 (by omega)
      have h2 : M * T < 2 ^ M * (2 ^ (lp + 1)) ^ (4 * d + 5) :=
        Nat.mul_lt_mul'' Nat.lt_two_pow_self (hT5.trans h1)
      rw [← pow_mul, ← pow_add] at h2
      have h3 : Nat.log 2 (M * T) < M + (lp + 1) * (4 * d + 5) :=
        Nat.log_lt_of_lt_pow (Nat.mul_pos hM (Nat.pos_of_ne_zero hT0)).ne' h2
      nlinarith
    have hex := OMAR6LogAux.exp_lin (2 * (k + 1) * (M + 18)) d hdd
    have hlin : 2 * (k + 1) * (M + 8 * d + 10) ≤ 2 * (k + 1) * (M + 18) * (d + 1) := by
      rw [Nat.mul_assoc (2 * (k + 1))]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    calc Nat.log 2 (M * T) * (2 * (k + 1)) ≤ lp * (M + 8 * d + 10) * (2 * (k + 1)) :=
          Nat.mul_le_mul_right _ hlog
      _ = lp * (2 * (k + 1) * (M + 8 * d + 10)) := by ring
      _ ≤ lp * (2 * (k + 1) * (M + 18) * (d + 1)) := Nat.mul_le_mul_left _ hlin
      _ ≤ lp * 2 ^ d := Nat.mul_le_mul_left _ hex
