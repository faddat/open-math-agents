import OMAStatements.S_mo_441390
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_441390.main := by
  intro a b c d e f g h h1 h2 A B Binv
  refine ⟨?_, ?_, ?_⟩
  · simp only [A, B, Binv, Matrix.mul_fin_two, Matrix.trace_fin_two_of]; ring
  · simp only [A, Matrix.mul_fin_two, Matrix.trace_fin_two_of]; linear_combination (-2) * h1
  · simp only [B, Binv, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> first | linear_combination h2 | ring
