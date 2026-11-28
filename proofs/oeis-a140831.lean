import OMAStatements.S_oeis_a140831
import Mathlib.Tactic

-- Credit: @Denyven

theorem OMA.solution : type_of% @OMA.S_oeis_a140831.main := by
  have h {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime) (h1 : p < q) (h2 : q < p ^ 2)
      (h3 : p ^ 2 ∣ n) (h4 : q ∣ n) (h5 : ¬q ^ 2 ∣ n) : OMA.S_oeis_a140831.inversion n := by
    have := (hp.pow_dvd_iff_le_factorization hn.ne').1 h3
    have := (hq.pow_dvd_iff_le_factorization hn.ne').not.1 h5
    have := (hq.dvd_iff_one_le_factorization hn.ne').1 h4
    refine ⟨hn, p, q, hp, hq, h1, (dvd_pow_self p two_ne_zero).trans h3, h4, ?_⟩
    rw [show n.factorization q = 1 by omega, pow_one]
    exact h2.trans_le (pow_le_pow_right' hp.one_le ‹2 ≤ _›)
  refine Set.infinite_of_injective_forall_mem (f := (3324 + 44100 * ·)) (fun a b h => by simpa using h)
    fun t => ⟨h (p := 2) (q := 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, h (p := 5) (q := 7) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num <;> omega
