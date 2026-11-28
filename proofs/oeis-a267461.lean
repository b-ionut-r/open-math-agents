import OMAStatements.S_oeis_a267461

namespace OMA.S_oeis_a267461

open PowerSeries





theorem eca133 (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] :
    eca 133 (decide A) (decide B) (decide C) =
      decide ((A ∧ B ∧ C) ∨ (¬A ∧ B ∧ ¬C) ∨ (¬A ∧ ¬B ∧ ¬C)) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC] <;> decide

/-- The pattern of stage `t ≥ 2`. -/
def P (t : ℕ) (i : ℤ) : Prop :=
  i > t ∨ i < -(t : ℤ) ∨ (i % 2 = 0 ∧ -((t : ℤ) - 2 - ((t % 2 : ℕ) : ℤ)) ≤ i ∧
    i ≤ (t : ℤ) - 2 - ((t % 2 : ℕ) : ℤ))

instance (t : ℕ) (i : ℤ) : Decidable (P t i) := by unfold P; infer_instance

theorem state_one (i : ℤ) : state 1 i = decide (i ≠ 1 ∧ i ≠ -1) := by
  show eca 133 (decide (i - 1 = 0)) (decide (i = 0)) (decide (i + 1 = 0)) = _
  rw [eca133]
  apply Bool.decide_congr
  omega

theorem state_two (i : ℤ) : state 2 i = decide (P 2 i) := by
  show eca 133 (state 1 (i - 1)) (state 1 i) (state 1 (i + 1)) = _
  rw [state_one, state_one, state_one, eca133]
  apply Bool.decide_congr
  unfold P
  omega

theorem state_pattern (t : ℕ) (ht : 2 ≤ t) (i : ℤ) : state t i = decide (P t i) := by
  induction t, ht using Nat.le_induction generalizing i with
  | base => exact state_two i
  | succ t ht ih =>
    show eca 133 (state t (i - 1)) (state t i) (state t (i + 1)) = _
    rw [ih, ih, ih, eca133]
    apply Bool.decide_congr
    unfold P
    have : (t + 1) % 2 = 1 - t % 2 := by omega
    rw [this]
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> rw [h] <;> push_cast <;> omega

theorem white_zero : white 0 = 0 := by decide +kernel

theorem white_one : white 1 = 2 := by decide +kernel

theorem white_pattern (t : ℕ) (ht : 2 ≤ t) : white t = t + 2 + t % 2 := by
  have hon : ((Finset.range (2 * t + 1)).filter fun k : ℕ =>
      ¬ (state t ((k : ℤ) - (t : ℤ)) = false)) =
      (Finset.range (t - 2 - t % 2 + 1)).image (fun j => 2 + t % 2 + 2 * j) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image, state_pattern t ht,
      Bool.not_eq_false, decide_eq_true_eq]
    unfold P
    constructor
    · rintro ⟨hk, h⟩
      have h2 : ((k : ℤ) - t) % 2 = 0 ∧ -((t : ℤ) - 2 - ((t % 2 : ℕ) : ℤ)) ≤ (k : ℤ) - t ∧
          (k : ℤ) - t ≤ (t : ℤ) - 2 - ((t % 2 : ℕ) : ℤ) := by omega
      push_cast at h2
      refine ⟨(k - 2 - t % 2) / 2, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      refine ⟨by omega, Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩ <;> push_cast <;> omega
  have hinj : Set.InjOn (fun j => 2 + t % 2 + 2 * j) (Finset.range (t - 2 - t % 2 + 1)) := by
    intro x _ y _ h; simp only at h; omega
  have hcard := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2 * t + 1)) (fun k : ℕ => state t ((k : ℤ) - (t : ℤ)) = false)
  rw [hon, Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_range] at hcard
  unfold white
  omega

/-- Control: the first twelve terms. -/
theorem first_terms : (List.range 12).map a = [0, 2, 6, 12, 18, 26, 34, 44, 54, 66, 78, 92] := by
  have h : ∀ t, 2 ≤ t → white t = t + 2 + t % 2 := white_pattern
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.map_append]
  simp [a, Finset.sum_range_succ, white_zero, white_one, h]

/-- Barker's closed form, as `4 a(n) = 2n^2 + 12n - (-1)^n - 7` for `n > 0`. -/
theorem closed_form (n : ℕ) (hn : 0 < n) :
    4 * (a n : ℤ) = 2 * (n : ℤ) ^ 2 + 12 * n - (-1) ^ n - 7 := by
  induction n, hn using Nat.le_induction with
  | base => simp [a, Finset.sum_range_succ, white_zero, white_one]
  | succ n hn ih =>
    have hs : a (n + 1) = a n + white (n + 1) := Finset.sum_range_succ _ _
    rw [hs, white_pattern (n + 1) (by omega)]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have e1 : ((-1 : ℤ)) ^ n = 1 := by rw [hk, ← two_mul, pow_mul]; norm_num
      have e2 : ((-1 : ℤ)) ^ (n + 1) = -1 := by rw [pow_succ, e1]; norm_num
      have hm : (n + 1) % 2 = 1 := by omega
      rw [e1] at ih; rw [e2, hm]; push_cast; linear_combination ih
    · have e1 : ((-1 : ℤ)) ^ n = -1 := by rw [hk, pow_succ, pow_mul]; norm_num
      have e2 : ((-1 : ℤ)) ^ (n + 1) = 1 := by rw [pow_succ, e1]; norm_num
      have hm : (n + 1) % 2 = 0 := by omega
      rw [e1] at ih; rw [e2, hm]; push_cast; linear_combination ih

end OMA.S_oeis_a267461

open PowerSeries OMA.S_oeis_a267461 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267461.main := by
  have r (k : ℕ) : (a (k + 5) : ℤ) = 2 * a (k + 4) - 2 * a (k + 2) + a (k + 1) := by
    have := closed_form (k + 5) (by omega)
    have := closed_form (k + 4) (by omega)
    have := closed_form (k + 2) (by omega)
    have := closed_form (k + 1) (by omega)
    simp [pow_succ] at *
    linarith
  refine ⟨closed_form, fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simp [r]
  · ring_nf
    ext n
    rcases n with _ | _ | _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, coeff_succ_mul_X, coeff_X_pow_mul', coeff_succ_X_mul, coeff_C_mul, -eq_intCast, r] <;> first | ring1 | simp [a, Finset.sum_range_succ, white_zero, white_one, white_pattern]
