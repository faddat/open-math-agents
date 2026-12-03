import OMAStatements.S_mo_134218
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_134218.main := by
  refine ⟨fun x => ?_, continuous_abs, not_differentiableAt_abs_zero⟩
  rw [abs_abs]
  have := Real.add_one_le_exp |x|
  nlinarith [abs_nonneg x]
