import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10
import Mathlib

/-! A set with no non-trivial two-term progression has at most one element, so `r 2 N ≤ 1`;
this is the lemma `r_two_le_one` proved inside the reduction itself. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10.H3 :=
  fun N => OMA.R_Erdos142_erdos_142_variants_lower_R10.r_two_le_one N
