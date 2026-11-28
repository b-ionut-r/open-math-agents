import OMAStatements.S_oeis_a203164
import Mathlib

open OMA.S_oeis_a203164 PowerSeries

lemma OMA.one (n : ℕ) : products (n + 1) =
    ((products n).1 * digit n, (products n).2 * digit n + (products n).1) := rfl

lemma OMA.four (n : ℕ) : products (n + 4) =
    (24 * (products n).1, 24 * (products n).2 + 50 * (products n).1) := by
  rw [OMA.one (n + 3), OMA.one (n + 2), OMA.one (n + 1), OMA.one n]
  have hd : ∀ k, digit k = digit (k % 4) := by
    intro k; simp only [digit, Nat.mod_mod]
  rw [hd n, hd (n + 1), hd (n + 2), hd (n + 3)]
  have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases this with h | h | h | h <;>
  · rw [show (n + 1) % 4 = (n % 4 + 1) % 4 by omega, show (n + 2) % 4 = (n % 4 + 2) % 4 by omega,
      show (n + 3) % 4 = (n % 4 + 3) % 4 by omega, h]
    simp only [digit]
    norm_num
    constructor <;> ring

lemma OMA.rec (m : ℕ) : a (m + 8) = 48 * a (m + 4) - 576 * a m := by
  simp only [a]
  rw [show m + 8 = (m + 4) + 4 by ring, OMA.four (m + 4), OMA.four m]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a203164.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    simp [OMA.rec]
  · simp only [map_ofNat]
    ring_nf
    ext n
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, coeff_succ_mul_X, coeff_X_pow_mul', coeff_succ_X_mul, coeff_C_mul, -eq_intCast, OMA.rec] <;> first | ring1 | decide
