import OMAStatements.S_mo_217830
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_217830.main := by
  intro k A h
  have h1 : A.det = (-1) ^ (2 * k + 1) * A.det := by
    conv_lhs => rw [← Matrix.det_transpose, h, Matrix.det_neg, Fintype.card_fin]
  have h2 : ((-1 : ℝ)) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [h2] at h1
  linarith
