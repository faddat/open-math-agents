import OMAStatements.S_oeis_a078943

open OMA.S_oeis_a078943 in
theorem OMA.solution : type_of% @OMA.S_oeis_a078943.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : a (k + 1 + 1) = (L (k + 1)).headD 0 := rfl
  have h2 : a (k + 1) = (L k).headD 0 := rfl
  rw [h1, h2]
  simp only [L, List.headD_cons]
  split_ifs with h
  · right; omega
  · left; rfl
