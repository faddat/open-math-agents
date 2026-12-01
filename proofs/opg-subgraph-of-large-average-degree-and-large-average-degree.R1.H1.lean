import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1
import Mathlib

/-!
# Proof of `opg-subgraph-of-large-average-degree-and-large-average-degree.R1.H1`

Bridge: keep the same `d`. The real hypothesis `d ≤ 2e/|V|` gives `d |V| ≤ 2e` (trivially when
`V` is empty), and the subgraph from the integer core has a finite nonempty vertex set, so
`k |H| ≤ 2 e_H` gives `k ≤ 2 e_H / |H|`.
-/

theorem OMA.solution :
    OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1.H1 := by
  intro h g k hg hk
  obtain ⟨d, hd⟩ := h g k hg hk
  refine ⟨d, fun V _ G hG => ?_⟩
  have hint : d * Fintype.card V ≤ 2 * G.edgeSet.ncard := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
    · rw [h0]
      simp
    · have hposR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hpos
      rw [le_div_iff₀ hposR] at hG
      exact_mod_cast hG
  obtain ⟨H, hne, hk2, hgirth⟩ := hd V G hint
  refine ⟨H, hne, ?_, hgirth⟩
  have hpos : 0 < H.verts.ncard := (Set.ncard_pos (Set.toFinite _)).2 hne
  have hposR : (0 : ℝ) < H.verts.ncard := by exact_mod_cast hpos
  rw [le_div_iff₀ hposR]
  exact_mod_cast hk2
