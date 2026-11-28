import OMAStatements.S_oeis_a267921

-- Credit: @DavidHallgren
namespace Rule243Proof

open OMA.S_oeis_a267921 PowerSeries

private theorem rule_formula (l c r : Bool) : rule l c r = (l || !c) := by
  cases l <;> cases c <;> cases r <;> decide

/-- At time n+1 the unique off cell is at position n on the full integer line. -/
private theorem row_shape (n : ℕ) (x : ℤ) : state (n+1) x = decide (x ≠ (n : ℤ)) := by
  induction n generalizing x with
  | zero =>
    simp only [state, step, initial, rule_formula, Nat.cast_zero]
    by_cases h : x = 0 <;> simp [h]
  | succ n ih =>
    change rule _ _ _ = _
    rw [rule_formula, ih, ih]
    by_cases h : x - 1 = (n : ℤ)
    · have hs : x = ((n+1 : ℕ) : ℤ) := by omega
      simp [hs]
    · have hs : x ≠ (n : ℤ) + 1 := by omega
      simp [h, hs]

private theorem encode_ones (g : Row) (l : ℤ) (m : ℕ)
    (h : ∀ i : ℕ, i < m → g (l + i) = true) : encode g l m + 1 = 2^m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have prev := ih (fun i hi => h i (by omega))
    simp only [encode, h k (by omega), bit, if_true, pow_succ]
    omega

/-- The cropped binary word consists of 2n+1 ones followed by 01 at time n+1. -/
private theorem value (n : ℕ) : a (n+1) + 3 = 8 * 4^n := by
  let l : ℤ := -((n+1 : ℕ) : ℤ)
  let m := 2*n+1
  have ones := encode_ones (state (n+1)) l m (by
    intro i hi
    rw [row_shape]
    simp only [decide_eq_true_eq]
    dsimp [m] at hi; dsimp [l]; omega)
  have hole : state (n+1) (l + m) = false := by
    rw [row_shape]; simp [l,m]; omega
  have last : state (n+1) (l + ((m+1 : ℕ) : ℤ)) = true := by
    rw [row_shape]; simp [l,m]; omega
  have powm : 2^m = 2*4^n := by
    dsimp [m]; rw [pow_succ, pow_mul]; ring
  change encode (state (n+1)) l (2*(n+1)+1) + 3 = _
  rw [show 2*(n+1)+1 = m+1+1 by dsimp [m]; omega]
  simp only [encode, hole, last, bit, if_true, Bool.false_eq_true, if_false]
  omega

private theorem recurrence (n : ℕ) (hn : 2 < n) :
    (a n : ℤ) = 5*(a (n-1) : ℤ) - 4*(a (n-2) : ℤ) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  have hv (j : ℕ) : (a (j+1) : ℤ) + 3 = 8 * (4 : ℤ)^j := by
    exact_mod_cast value j
  have h0 := hv k
  have h1 : (a (k+2) : ℤ) + 3 = 8 * (4 : ℤ)^(k+1) := hv (k+1)
  have h2 : (a (k+3) : ℤ) + 3 = 8 * (4 : ℤ)^(k+2) := hv (k+2)
  rw [pow_succ] at h1
  rw [pow_succ, pow_succ] at h2
  change (a (k+3) : ℤ) = 5*(a (k+2) : ℤ) - 4*(a (k+1) : ℤ)
  linarith only [h0, h1, h2]

private theorem generating_function :
    series * ((1-X)*(1-4*X)) = 1 + 8*X^2 := by
  have r (k : ℕ) : (a (k + 3) : ℤ) = 5 * a (k + 2) - 4 * a (k + 1) := recurrence (k + 3) (by omega)
  simp only [series, map_ofNat]
  ring_nf
  ext n
  rcases n with _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, coeff_succ_mul_X, coeff_X_pow_mul', coeff_succ_X_mul, coeff_C_mul, -eq_intCast, r] <;> first | ring1 | decide

end Rule243Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a267921.main :=
  ⟨Rule243Proof.recurrence, Rule243Proof.generating_function⟩
