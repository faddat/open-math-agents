import OMAStatements.S_mo_212540
import Mathlib

open OMA.S_mo_212540


theorem OMA.solution : type_of% @OMA.S_mo_212540.main := by
  intro w c hw hz hpos
  set S := {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc 0 t)} with hS
  have hmem : ∀ ε > 0, ∃ t ∈ S, t < ε := by
    intro ε hε
    obtain ⟨t, ht0, htε, hwt⟩ := hz ε hε
    refine ⟨t, ⟨ht0, ?_⟩, htε⟩
    rw [hwt, abs_zero, mul_zero]
    obtain ⟨s, hs, hws⟩ := hpos t ht0
    have hbdd : BddAbove (w '' Set.Icc 0 t) := (isCompact_Icc.image hw).bddAbove
    exact lt_of_lt_of_le hws (le_csSup hbdd ⟨s, hs, rfl⟩)
  have hne : S.Nonempty := by
    obtain ⟨t, ht, _⟩ := hmem 1 one_pos
    exact ⟨t, ht⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.le⟩
  apply le_antisymm
  · by_contra h
    push_neg at h
    obtain ⟨t, ht, htε⟩ := hmem _ h
    exact absurd (csInf_le hbdd ht) (not_le.mpr htε)
  · exact le_csInf hne fun t ht => ht.1.le
