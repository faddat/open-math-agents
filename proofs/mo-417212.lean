import OMAStatements.S_mo_417212

theorem OMA.solution : type_of% @OMA.S_mo_417212.main := by
  intro n
  constructor
  · rintro ⟨a, b, rfl⟩
    omega
  · intro h
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m, 0, by omega⟩
    · exact ⟨m - 1, 1, by omega⟩
