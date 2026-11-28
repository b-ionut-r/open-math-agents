import OMAStatements.S_oeis_a308090
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a308090.main := by
  intro n hn ha
  by_contra hp
  obtain ⟨d, hd, h2, h3⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
  have hf : d ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
  rw [← ha, OMA.S_oeis_a308090.a] at hd
  have hg := hd.trans (Nat.gcd_dvd_left _ _)
  have := Nat.dvd_one.1 (Nat.Coprime.pow n n (by decide : Nat.Coprime 2 3) ▸ Nat.dvd_gcd
    ((Nat.dvd_add_iff_left hf).2 (hg.trans (Nat.gcd_dvd_left _ _)))
    ((Nat.dvd_add_iff_left hf).2 (hg.trans (Nat.gcd_dvd_right _ _))))
  omega
