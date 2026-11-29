import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R1_H2_R2
import Mathlib
namespace OMAProof99704H1
open EuclideanGeometry
open scoped Classical
lemma cnt_left (E : Finset (ℝ² × ℝ²)) (A B : Finset ℝ²) (x : ℝ²) (hx : x ∈ A) :
    (E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)).card =
      (E.filter (fun e => e.1 ∈ A.erase x ∧ e.2 ∈ B)).card + (B.filter (fun y => (x, y) ∈ E)).card := by
  classical
  have h1 : (E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)).filter (fun e => e.1 ≠ x) =
      E.filter (fun e => e.1 ∈ A.erase x ∧ e.2 ∈ B) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have h2 : ((E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)).filter (fun e => ¬ e.1 ≠ x)).card =
      (B.filter (fun y => (x, y) ∈ E)).card := by
    refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
    · intro e he
      obtain ⟨he1, hex⟩ := Finset.mem_filter.mp he
      obtain ⟨heE, -, heB⟩ := Finset.mem_filter.mp he1
      have hex' := not_not.mp hex
      refine Finset.mem_filter.mpr ⟨heB, ?_⟩
      rw [← hex']
      exact heE
    · intro e1 he1 e2 he2 h
      have a1 := not_not.mp (Finset.mem_filter.mp he1).2
      have a2 := not_not.mp (Finset.mem_filter.mp he2).2
      exact Prod.ext (a1.trans a2.symm) h
    · intro y hy
      obtain ⟨hyB, hyE⟩ := Finset.mem_filter.mp hy
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyE, hx, hyB⟩, not_not.mpr rfl⟩, rfl⟩
  have := Finset.card_filter_add_card_filter_not (s := E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B))
    (fun e => e.1 ≠ x)
  rw [h1, h2] at this
  omega

lemma cnt_right (E : Finset (ℝ² × ℝ²)) (A B : Finset ℝ²) (y : ℝ²) (hy : y ∈ B) :
    (E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)).card =
      (E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B.erase y)).card + (A.filter (fun x => (x, y) ∈ E)).card := by
  classical
  have h1 : (E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)).filter (fun e => e.2 ≠ y) =
      E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B.erase y) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  have h2 : ((E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)).filter (fun e => ¬ e.2 ≠ y)).card =
      (A.filter (fun x => (x, y) ∈ E)).card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      obtain ⟨he1, hey⟩ := Finset.mem_filter.mp he
      obtain ⟨heE, heA, -⟩ := Finset.mem_filter.mp he1
      have hey' := not_not.mp hey
      refine Finset.mem_filter.mpr ⟨heA, ?_⟩
      rw [← hey']
      exact heE
    · intro e1 he1 e2 he2 h
      have a1 := not_not.mp (Finset.mem_filter.mp he1).2
      have a2 := not_not.mp (Finset.mem_filter.mp he2).2
      exact Prod.ext h (a1.trans a2.symm)
    · intro x hx
      obtain ⟨hxA, hxE⟩ := Finset.mem_filter.mp hx
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxE, hxA, hy⟩, not_not.mpr rfl⟩, rfl⟩
  have := Finset.card_filter_add_card_filter_not (s := E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B))
    (fun e => e.2 ≠ y)
  rw [h1, h2] at this
  omega

theorem main : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R1_H2_R2.H1 := by
  intro V E d hEV hd hE
  classical
  have key : ∀ m : ℕ, ∀ A B : Finset ℝ², A.card + B.card = m →
      ((A.card : ℝ) + B.card) * d < (E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)).card →
      ∃ A B : Finset ℝ², A.Nonempty ∧ B.Nonempty ∧
        (∀ x ∈ A, d ≤ ((B.filter (fun y => (x, y) ∈ E)).card : ℝ)) ∧
        (∀ y ∈ B, d ≤ ((A.filter (fun x => (x, y) ∈ E)).card : ℝ)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro A B hm hc
    by_cases hx : ∃ x ∈ A, ((B.filter (fun y => (x, y) ∈ E)).card : ℝ) < d
    · obtain ⟨x, hxA, hxd⟩ := hx
      have hcnt := cnt_left E A B x hxA
      have hcA := Finset.card_erase_add_one hxA
      refine ih ((A.erase x).card + B.card) (by omega) (A.erase x) B rfl ?_
      have hcntR : ((E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)).card : ℝ) =
          (E.filter (fun e => e.1 ∈ A.erase x ∧ e.2 ∈ B)).card +
            (B.filter (fun y => (x, y) ∈ E)).card := by exact_mod_cast hcnt
      have hcAR : ((A.erase x).card : ℝ) + 1 = A.card := by exact_mod_cast hcA
      rw [← hcAR] at hc
      linarith
    · by_cases hy : ∃ y ∈ B, ((A.filter (fun x => (x, y) ∈ E)).card : ℝ) < d
      · obtain ⟨y, hyB, hyd⟩ := hy
        have hcnt := cnt_right E A B y hyB
        have hcB := Finset.card_erase_add_one hyB
        refine ih (A.card + (B.erase y).card) (by omega) A (B.erase y) rfl ?_
        have hcntR : ((E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)).card : ℝ) =
            (E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B.erase y)).card +
              (A.filter (fun x => (x, y) ∈ E)).card := by exact_mod_cast hcnt
        have hcBR : ((B.erase y).card : ℝ) + 1 = B.card := by exact_mod_cast hcB
        rw [← hcBR] at hc
        linarith
      · push Not at hx hy
        have hpos : 0 < (E.filter (fun e => e.1 ∈ A ∧ e.2 ∈ B)).card := by
          have h0 : (0 : ℝ) ≤ ((A.card : ℝ) + B.card) * d := by positivity
          exact_mod_cast (lt_of_le_of_lt h0 hc)
        obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
        obtain ⟨-, he1, he2⟩ := Finset.mem_filter.mp he
        exact ⟨A, B, ⟨e.1, he1⟩, ⟨e.2, he2⟩, hx, hy⟩
  apply key _ V V rfl
  have e : E.filter (fun e => e.1 ∈ V ∧ e.2 ∈ V) = E :=
    Finset.filter_true_of_mem (fun e he => Finset.mem_product.mp (hEV he))
  rw [e]
  linarith

end OMAProof99704H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R1_H2_R2.H1 := OMAProof99704H1.main
