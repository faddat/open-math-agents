import OMAStatements.S_mo_510172
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510172.main := by
  intro G _ _ _ _ t _ _ _ _ _
  have hw : WeaklyLocallyCompactSpace G := by
    refine ⟨fun x => ?_⟩
    by_cases hs : ∃ b : G, b ≠ 0
    · obtain ⟨b, hb⟩ := hs
      have ha : 0 < |b| := abs_pos.2 hb
      refine ⟨Set.Icc (x - |b|) (x + |b|), isCompact_Icc, Icc_mem_nhds ?_ ?_⟩
      · exact sub_lt_self x ha
      · exact lt_add_of_pos_right x ha
    · push_neg at hs
      refine ⟨Set.univ, ?_, Filter.univ_mem⟩
      have : (Set.univ : Set G) = {0} := by
        ext y; simp [hs y]
      rw [this]
      exact isCompact_singleton
  exact ⟨t, inferInstance, inferInstance, inferInstance⟩
