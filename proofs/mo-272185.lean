import OMAStatements.S_mo_272185
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_272185.main := by
  intro n U Y hU
  have e : (Matrix.conjTranspose (Matrix.conjTranspose U * Y * U)) * (Matrix.conjTranspose U * Y * U)
      = Matrix.conjTranspose U * (Matrix.conjTranspose Y * Y) * U := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (Matrix.conjTranspose U), hU, Matrix.one_mul]
  rw [e, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
