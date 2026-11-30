import OMAStatements.S_mo_460712

theorem OMA.solution : type_of% @OMA.S_mo_460712.main := by
  intro G _ _ p hp
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  exact ⟨P, P.isPGroup', P.not_dvd_index⟩
