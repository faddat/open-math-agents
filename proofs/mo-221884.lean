import OMAStatements.S_mo_221884
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_221884.main := by
  intro x y
  refine ⟨by ring, by ring, fun h => ?_⟩
  rcases h with h | h
  · have hx : 0 < x ^ 2 := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 h))
    nlinarith [sq_nonneg y]
  · have hy : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 h))
    nlinarith [sq_nonneg x]
