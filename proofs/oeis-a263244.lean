import OMAStatements.S_oeis_a263244

-- Problem: A263244: Binary representation of the n-th iteration of the Rule 155 elementary cellular automaton starting with a single ON (black) cell
-- Upstream: formal-conjectures statements/oeis-a263244.lean:0 (declaration OMA.S_oeis_a263244.main)
-- Credit: @marcelopierry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Proof_oeis_a263244

open OMA.S_oeis_a263244
open PowerSeries

private lemma ruleOut_155 (l c r : Bool) :
    ruleOut 155 l c r =
      match l, c, r with
      | false, false, false => true
      | false, false, true  => true
      | false, true,  false => false
      | false, true,  true  => true
      | true,  false, false => true
      | true,  false, true  => false
      | true,  true,  false => false
      | true,  true,  true  => true := by
  cases l <;> cases c <;> cases r <;> decide

private lemma cell_155_step_odd (p i : ℤ) :
    ruleOut 155 (decide (i - 1 ≠ p)) (decide (i ≠ p)) (decide (i + 1 ≠ p)) =
      decide (i ≠ p - 1 ∧ i ≠ p) := by
  by_cases h1 : i = p - 1
  · rw [h1]
    have ha : p - 1 - 1 ≠ p := by omega
    have hb : p - 1 ≠ p := by omega
    have hc : p - 1 + 1 = p := by omega
    simp [ruleOut_155, ha, hb, hc]
  · by_cases h2 : i = p
    · rw [h2]
      have ha : p - 1 ≠ p := by omega
      have hc : p + 1 ≠ p := by omega
      simp [ruleOut_155, ha, hc]
    · by_cases h3 : i = p + 1
      · rw [h3]
        have ha : p + 1 - 1 = p := by omega
        have hb : p + 1 ≠ p := by omega
        have hc : p + 1 + 1 ≠ p := by omega
        have hd : p + 1 ≠ p - 1 := by omega
        simp [ruleOut_155, ha, hb, hc, hd]
      · have ha : i - 1 ≠ p := by omega
        have hc : i + 1 ≠ p := by omega
        simp [ruleOut_155, ha, h2, hc, h1]

private lemma cell_155_step_even (p i : ℤ) :
    ruleOut 155 (decide (i - 1 ≠ p ∧ i - 1 ≠ p + 1))
      (decide (i ≠ p ∧ i ≠ p + 1))
      (decide (i + 1 ≠ p ∧ i + 1 ≠ p + 1)) =
      decide (i ≠ p - 1) := by
  by_cases h1 : i = p - 1
  · rw [h1]
    have ha1 : p - 1 - 1 ≠ p := by omega
    have ha2 : p - 1 - 1 ≠ p + 1 := by omega
    have hb1 : p - 1 ≠ p := by omega
    have hb2 : p - 1 ≠ p + 1 := by omega
    have hc1 : p - 1 + 1 = p := by omega
    simp [ruleOut_155, ha1, ha2, hb1, hb2, hc1]
  · by_cases h2 : i = p
    · rw [h2]
      have ha1 : p - 1 ≠ p := by omega
      have ha2 : p - 1 ≠ p + 1 := by omega
      have hd : p ≠ p - 1 := by omega
      simp [ruleOut_155, ha1, ha2, hd]
    · by_cases h3 : i = p + 1
      · rw [h3]
        have ha1 : p + 1 - 1 = p := by omega
        have hc1 : p + 1 + 1 ≠ p := by omega
        have hc2 : p + 1 + 1 ≠ p + 1 := by omega
        have hd : p + 1 ≠ p - 1 := by omega
        simp [ruleOut_155, ha1, hc1, hc2, hd]
      · by_cases h4 : i = p + 2
        · rw [h4]
          have ha2 : p + 2 - 1 = p + 1 := by omega
          have hb1 : p + 2 ≠ p := by omega
          have hb2 : p + 2 ≠ p + 1 := by omega
          have hc1 : p + 2 + 1 ≠ p := by omega
          have hc2 : p + 2 + 1 ≠ p + 1 := by omega
          have hd : p + 2 ≠ p - 1 := by omega
          simp [ruleOut_155, ha2, hb1, hb2, hc1, hc2, hd]
        · have ha1 : i - 1 ≠ p := by omega
          have ha2 : i - 1 ≠ p + 1 := by omega
          have hc1 : i + 1 ≠ p := by omega
          have hc2 : i + 1 ≠ p + 1 := by omega
          simp [ruleOut_155, ha1, ha2, h2, h3, hc1, hc2, h1]

private lemma cell_155_formula :
    ∀ t : ℕ, 1 ≤ t → ∀ i : ℤ,
      cell 155 t i =
        if Odd t then decide (i ≠ 1 - (t : ℤ))
        else decide (i ≠ 1 - (t : ℤ) ∧ i ≠ 2 - (t : ℤ)) := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      intro i
      change ruleOut 155 (decide (i - 1 = 0)) (decide (i = 0)) (decide (i + 1 = 0)) =
        if Odd (1 : ℕ) then decide (i ≠ 1 - ((1 : ℕ) : ℤ))
        else decide (i ≠ 1 - ((1 : ℕ) : ℤ) ∧ i ≠ 2 - ((1 : ℕ) : ℤ))
      simp only [Nat.cast_one, sub_self, show Odd (1 : ℕ) from ⟨0, rfl⟩, ite_true]
      by_cases h0 : i = 0
      · rw [h0]; simp [ruleOut_155]
      · by_cases hm : i = -1
        · rw [hm]; simp [ruleOut_155]
        · by_cases hp : i = 1
          · rw [hp]; simp [ruleOut_155]
          · have h1 : i - 1 ≠ 0 := by omega
            have h2 : i + 1 ≠ 0 := by omega
            simp [ruleOut_155, h0, h1, h2]
    | succ t =>
      have hprev := ih (by omega)
      intro i
      change ruleOut 155 (cell 155 (t + 1) (i - 1)) (cell 155 (t + 1) i)
          (cell 155 (t + 1) (i + 1)) = _
      rw [hprev, hprev, hprev]
      by_cases hodd : Odd (t + 1)
      · have hnot : ¬ Odd (t + 2) := by
          obtain ⟨k, hk⟩ := hodd
          intro ⟨m, hm⟩
          omega
        simp only [hodd, hnot, ite_true, ite_false]
        rw [cell_155_step_odd (1 - ((t + 1 : ℕ) : ℤ)) i]
        have hp1 : 1 - ((t + 1 : ℕ) : ℤ) - 1 = 1 - ((t + 2 : ℕ) : ℤ) := by push_cast; omega
        have hp2 : 1 - ((t + 1 : ℕ) : ℤ) = 2 - ((t + 2 : ℕ) : ℤ) := by push_cast; omega
        rw [hp1, hp2]
      · have hodd2 : Odd (t + 2) := by
          rcases Nat.even_or_odd (t + 1) with ⟨k, hk⟩ | h
          · exact ⟨k, by omega⟩
          · exact (hodd h).elim
        simp only [hodd, hodd2, ite_true, ite_false]
        have hp2 : 2 - ((t + 1 : ℕ) : ℤ) = (1 - ((t + 1 : ℕ) : ℤ)) + 1 := by omega
        rw [hp2, cell_155_step_even (1 - ((t + 1 : ℕ) : ℤ)) i]
        have hp1 : 1 - ((t + 1 : ℕ) : ℤ) - 1 = 1 - ((t + 2 : ℕ) : ℤ) := by push_cast; omega
        rw [hp1]

private lemma sum_ten_pow_rev (m : ℕ) :
    9 * ∑ j ∈ Finset.range (m + 1), (10 : ℤ) ^ (m - j) = 10 ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        ∑ j ∈ Finset.range (m + 1), (10 : ℤ) ^ (m + 1 - j) =
          10 * ∑ j ∈ Finset.range (m + 1), (10 : ℤ) ^ (m - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ']
    rw [hsplit, Nat.sub_self, pow_zero]
    linarith [pow_succ (10 : ℤ) (m + 1)]

private lemma a_zero : a 0 = 1 := by
  simp [a, cell]

private lemma a_odd_mul9 (n : ℕ) (hn : Odd n) : 9 * a n = 91 * 10 ^ (2 * n - 1) - 1 := by
  have h1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  have hsum : a n = ∑ j ∈ Finset.range (2 * n + 1),
      ((10 : ℤ) ^ (2 * n - j) - if j = 1 then (10 : ℤ) ^ (2 * n - j) else 0) := by
    unfold a
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cell_155_formula n h1 ((j : ℤ) - n), if_pos hn]
    by_cases hj : j = 1
    · subst hj
      simp
    · have hne : (j : ℤ) - (n : ℤ) ≠ 1 - (n : ℤ) := by omega
      simp [hj, hne]
  have hmem : 1 ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
  have heq : a n = (∑ j ∈ Finset.range (2 * n + 1), (10 : ℤ) ^ (2 * n - j)) -
      (10 : ℤ) ^ (2 * n - 1) := by
    rw [hsum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' (Finset.range (2 * n + 1)) 1 (fun j => (10 : ℤ) ^ (2 * n - j)),
      if_pos hmem]
  have hgeom := sum_ten_pow_rev (2 * n)
  have hpow : (10 : ℤ) ^ (2 * n + 1) = 100 * (10 : ℤ) ^ (2 * n - 1) := by
    rw [show 2 * n + 1 = (2 * n - 1) + 2 by omega, pow_add]
    ring
  linarith

private lemma a_even_mul9 (n : ℕ) (h0 : 0 < n) (hn : Even n) :
    9 * a n = 901 * 10 ^ (2 * n - 2) - 1 := by
  have h2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr hn
  have hsum : a n = ∑ j ∈ Finset.range (2 * n + 1),
      ((10 : ℤ) ^ (2 * n - j) - (if j = 1 then (10 : ℤ) ^ (2 * n - j) else 0) -
        (if j = 2 then (10 : ℤ) ^ (2 * n - j) else 0)) := by
    unfold a
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cell_155_formula n (by omega) ((j : ℤ) - n), if_neg hnot]
    by_cases hj1 : j = 1
    · subst hj1
      simp
    · by_cases hj2 : j = 2
      · subst hj2
        simp
      · have hne1 : (j : ℤ) - (n : ℤ) ≠ 1 - (n : ℤ) := by omega
        have hne2 : (j : ℤ) - (n : ℤ) ≠ 2 - (n : ℤ) := by omega
        simp [hj1, hj2, hne1, hne2]
  have hmem1 : 1 ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
  have hmem2 : 2 ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
  have heq : a n = (∑ j ∈ Finset.range (2 * n + 1), (10 : ℤ) ^ (2 * n - j)) -
      (10 : ℤ) ^ (2 * n - 1) - (10 : ℤ) ^ (2 * n - 2) := by
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' (Finset.range (2 * n + 1)) 1 (fun j => (10 : ℤ) ^ (2 * n - j)),
      if_pos hmem1,
      Finset.sum_ite_eq' (Finset.range (2 * n + 1)) 2 (fun j => (10 : ℤ) ^ (2 * n - j)),
      if_pos hmem2]
  have hgeom := sum_ten_pow_rev (2 * n)
  have hp1 : (10 : ℤ) ^ (2 * n + 1) = 1000 * (10 : ℤ) ^ (2 * n - 2) := by
    rw [show 2 * n + 1 = (2 * n - 2) + 3 by omega, pow_add]
    ring
  have hp2 : (10 : ℤ) ^ (2 * n - 1) = 10 * (10 : ℤ) ^ (2 * n - 2) := by
    rw [show 2 * n - 1 = (2 * n - 2) + 1 by omega, pow_succ]
    ring
  linarith

private lemma a_step2 (m : ℕ) (hm : 1 ≤ m) : a (m + 2) = 10000 * a m + 1111 := by
  rcases Nat.even_or_odd m with he | ho
  · have he2 : Even (m + 2) := by obtain ⟨k, rfl⟩ := he; exact ⟨k + 1, by omega⟩
    have h1 := a_even_mul9 (m + 2) (by omega) he2
    have h2 := a_even_mul9 m (by omega) he
    have hp : (10 : ℤ) ^ (2 * (m + 2) - 2) = 10000 * (10 : ℤ) ^ (2 * m - 2) := by
      rw [show 2 * (m + 2) - 2 = (2 * m - 2) + 4 by omega, pow_add]
      ring
    linarith
  · have ho2 : Odd (m + 2) := by obtain ⟨k, rfl⟩ := ho; exact ⟨k + 1, by omega⟩
    have h1 := a_odd_mul9 (m + 2) ho2
    have h2 := a_odd_mul9 m ho
    have hp : (10 : ℤ) ^ (2 * (m + 2) - 1) = 10000 * (10 : ℤ) ^ (2 * m - 1) := by
      rw [show 2 * (m + 2) - 1 = (2 * m - 1) + 4 by omega, pow_add]
      ring
    linarith

private lemma a_rec : ∀ n > 3, a n = a (n - 1) + 10000 * a (n - 2) - 10000 * a (n - 3) := by
  intro n hn
  have h1 := a_step2 (n - 2) (by omega)
  have h2 := a_step2 (n - 3) (by omega)
  rw [show n - 2 + 2 = n by omega] at h1
  rw [show n - 3 + 2 = n - 1 by omega] at h2
  linarith

private lemma a_one : a 1 = 101 := by
  have h := a_odd_mul9 1 ⟨0, rfl⟩; norm_num at h; omega

private lemma a_two : a 2 = 10011 := by
  have h := a_even_mul9 2 (by omega) ⟨1, rfl⟩; norm_num at h; omega

private lemma a_three : a 3 = 1011111 := by
  have h := a_odd_mul9 3 ⟨1, rfl⟩; norm_num at h; omega

private lemma gf_eq :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 100 * X) * (1 + 100 * X)) =
      1 + 100 * X - 90 * X ^ 2 + 1100 * X ^ 3 := by
  have r (k : ℕ) : a (k + 4) = a (k + 3) + 10000 * a (k + 2) - 10000 * a (k + 1) := by
    simpa using a_rec (k + 4) (by omega)
  ring_nf
  ext n
  rcases n with _ | _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, coeff_succ_mul_X, coeff_X_pow_mul', coeff_succ_X_mul, coeff_C_mul, r, a_zero, a_one, a_two, a_three] <;> ring

private lemma a_odd_floor (n : ℕ) (hn : Odd n) :
    (a n : ℚ) =
      ((⌊(91 * (100 : ℚ) ^ (((n : ℤ) - 1) / 2) * (10 : ℚ) ^ (n : ℤ) / 9 : ℚ)⌋ : ℤ) : ℚ) := by
  obtain ⟨k, rfl⟩ := hn
  have h9 := a_odd_mul9 (2 * k + 1) ⟨k, rfl⟩
  have hdiv : (((2 * k + 1 : ℕ) : ℤ) - 1) / 2 = (k : ℤ) := by omega
  rw [hdiv]
  have hval : (91 * (100 : ℚ) ^ (k : ℤ) * (10 : ℚ) ^ ((2 * k + 1 : ℕ) : ℤ) / 9 : ℚ) =
      (a (2 * k + 1) : ℚ) + 1 / 9 := by
    have h9q : 9 * (a (2 * k + 1) : ℚ) = 91 * (10 : ℚ) ^ (2 * (2 * k + 1) - 1) - 1 := by
      exact_mod_cast h9
    simp only [zpow_natCast]
    have h100 : (100 : ℚ) ^ k = (10 : ℚ) ^ (2 * k) := by
      rw [pow_mul]
      norm_num
    rw [h100]
    have hpow : (10 : ℚ) ^ (2 * (2 * k + 1) - 1) = (10 : ℚ) ^ (2 * k) * (10 : ℚ) ^ (2 * k + 1) := by
      rw [show 2 * (2 * k + 1) - 1 = 2 * k + (2 * k + 1) by omega, pow_add]
    rw [hpow] at h9q
    linarith
  have hfl : ⌊(91 * (100 : ℚ) ^ (k : ℤ) * (10 : ℚ) ^ ((2 * k + 1 : ℕ) : ℤ) / 9 : ℚ)⌋ =
      a (2 * k + 1) := by
    rw [hval, Int.floor_eq_iff]
    constructor <;> linarith
  rw [hfl]

private lemma a_even_floor (n : ℕ) (hn : Even n) :
    (a n : ℚ) =
      ((⌊(901 * (100 : ℚ) ^ ((n : ℤ) / 2 - 1) * (10 : ℚ) ^ (n : ℤ) / 9 : ℚ)⌋ : ℤ) : ℚ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [a_zero]
    have hfl : ⌊(901 * (100 : ℚ) ^ (((0 : ℕ) : ℤ) / 2 - 1) * (10 : ℚ) ^ ((0 : ℕ) : ℤ) / 9 : ℚ)⌋ =
        (1 : ℤ) := by
      rw [Int.floor_eq_iff]
      norm_num
    rw [hfl]
  · obtain ⟨k, hk⟩ := hn
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hneq : n = 2 * m + 2 := by omega
    subst hneq
    have h9 := a_even_mul9 (2 * m + 2) (by omega) ⟨m + 1, by omega⟩
    have hdiv : ((2 * m + 2 : ℕ) : ℤ) / 2 - 1 = (m : ℤ) := by omega
    rw [hdiv]
    have hval : (901 * (100 : ℚ) ^ (m : ℤ) * (10 : ℚ) ^ ((2 * m + 2 : ℕ) : ℤ) / 9 : ℚ) =
        (a (2 * m + 2) : ℚ) + 1 / 9 := by
      have h9q : 9 * (a (2 * m + 2) : ℚ) = 901 * (10 : ℚ) ^ (2 * (2 * m + 2) - 2) - 1 := by
        exact_mod_cast h9
      simp only [zpow_natCast]
      have h100 : (100 : ℚ) ^ m = (10 : ℚ) ^ (2 * m) := by
        rw [pow_mul]
        norm_num
      rw [h100]
      have hpow : (10 : ℚ) ^ (2 * (2 * m + 2) - 2) =
          (10 : ℚ) ^ (2 * m) * (10 : ℚ) ^ (2 * m + 2) := by
        rw [show 2 * (2 * m + 2) - 2 = 2 * m + (2 * m + 2) by omega, pow_add]
      rw [hpow] at h9q
      linarith
    have hfl : ⌊(901 * (100 : ℚ) ^ (m : ℤ) * (10 : ℚ) ^ ((2 * m + 2 : ℕ) : ℤ) / 9 : ℚ)⌋ =
        a (2 * m + 2) := by
      rw [hval, Int.floor_eq_iff]
      constructor <;> linarith
    rw [hfl]

end OMA.Proof_oeis_a263244

theorem OMA.solution : type_of% @OMA.S_oeis_a263244.main := by
  exact ⟨OMA.Proof_oeis_a263244.a_rec,
    OMA.Proof_oeis_a263244.gf_eq,
    OMA.Proof_oeis_a263244.a_odd_floor,
    OMA.Proof_oeis_a263244.a_even_floor⟩
