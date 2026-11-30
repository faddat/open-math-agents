import OMAStatements.S_mo_26615

theorem OMA.solution : type_of% @OMA.S_mo_26615.main := by
  refine ⟨1 / 10000, by norm_num, ?_⟩
  intro x y hpos hlt
  simp only [OMA.S_mo_26615.f]
  have hsq : 0 ≤ (x * y - 10000 * y ^ 7) ^ 2 := sq_nonneg _
  have hy2 : y ^ 2 < 1 / 10000 := by nlinarith [sq_nonneg x]
  have hy4 : y ^ 4 < 1 / 100000000 := by
    have h0 : 0 ≤ y ^ 2 := sq_nonneg y
    have : y ^ 4 = y ^ 2 * y ^ 2 := by ring
    rw [this]; nlinarith
  have hy10 : 0 ≤ y ^ 10 := by positivity
  have hx10 : 0 ≤ x ^ 10 := by positivity
  have hxy : 0 ≤ x ^ 2 * y ^ 2 := by positivity
  have key : 50000000 * y ^ 14 ≤ y ^ 10 / 2 := by
    have : y ^ 14 = y ^ 4 * y ^ 10 := by ring
    rw [this]; nlinarith
  have hexp : x ^ 2 * y ^ 2 / 2 + 50000000 * y ^ 14 - 10000 * x * y ^ 8
      = (x * y - 10000 * y ^ 7) ^ 2 / 2 := by ring
  rcases eq_or_ne y 0 with rfl | hy
  · have hx : x ≠ 0 := by
      rintro rfl; simp at hpos
    have : 0 < x ^ 10 := by positivity
    norm_num; linarith
  · have : 0 < y ^ 10 := by positivity
    norm_num
    nlinarith
