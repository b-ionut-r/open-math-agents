import OMAReductions.R_Erdos364_erdos_364_R1

theorem OMA.solution : OMA.R_Erdos364_erdos_364_R1.H2 := by
  rintro n h0 h7 h8 ⟨a, b, c⟩
  have p (m) (hm : Nat.Powerful m) (h : m ≠ 0) : m % 3 = 0 → m % 9 = 0 := fun h3 => by
    have := hm 3 (Nat.mem_primeFactors.2 ⟨Nat.prime_three, by omega, h⟩)
    omega
  have := p _ a (by omega)
  have := p _ b (by omega)
  have := p _ c (by omega)
  omega
