import OMAStatements.S_mo_210195
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_210195.main := by
  intro c x y
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hx : x = 0 := by
      have : x ^ 99 = 0 := by linarith
      simpa using this
    have hy : y = 0 := by
      have : y ^ 99 = 0 := by linarith
      simpa using this
    subst hx hy
    refine ⟨rfl, rfl, by simpa using h1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num
