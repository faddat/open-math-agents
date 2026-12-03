import OMAStatements.S_mo_262264
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_262264.main := by
  intro q φ
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Complex.norm_exp_ofReal_mul_I]
  simp
