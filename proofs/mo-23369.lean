import OMAStatements.S_mo_23369

theorem OMA.solution : type_of% @OMA.S_mo_23369.main := by
  intro X Y _ _ q hc hs ho I
  have h : IsOpenQuotientMap (Pi.map (fun _ : I => q)) :=
    IsOpenQuotientMap.piMap (fun _ => ⟨hs, hc, ho⟩)
  exact h.isQuotientMap
