import OMAStatements.S_mo_231671

open OMA.S_mo_231671 in
theorem OMA.solution : type_of% @OMA.S_mo_231671.main := by
  intro n points k huniq tour htour
  have hne : (tours n).Nonempty := ⟨tour, htour.1⟩
  obtain ⟨m, hm, hmin⟩ := (tours n).exists_min_image (tourLength points) hne
  have hmLO : locallyOptimal points k m := by
    unfold locallyOptimal
    exact ⟨hm, fun other ho _ => hmin other ho⟩
  obtain ⟨u, _, hu⟩ := huniq
  have e1 := hu tour htour
  have e2 := hu m hmLO
  have : tour = m := e1.trans e2.symm
  subst this
  exact hmin
