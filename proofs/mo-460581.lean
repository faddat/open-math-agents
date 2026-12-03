import OMAStatements.S_mo_460581
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_460581.main := by
  intro a b h P
  have hP2 : P * P = P := by
    ext i j; fin_cases i <;> fin_cases j
    · simp [P, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination a^2 * h
    · simp [P, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination a*b * h
    · simp [P, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination a*b * h
    · simp [P, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination b^2 * h
  refine ⟨?_, by rw [hP2, hP2, sub_self], fun v => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P] <;> ring
  · simp [P, Fin.sum_univ_two]
    nlinarith [sq_nonneg (a * v 0 + b * v 1)]
