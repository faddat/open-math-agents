import OMAStatements.S_mo_386620
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  refine ⟨fun A B C => ⟨?_, ?_, ?_⟩, ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, 0, 0],
    !![1 / 2, 0, 0; 0, -1 / 2, 0; 0, 0, 0], ?_, ?_, ?_, ?_⟩⟩
  · unfold OMA.S_mo_386620.omega
    simp only [sub_mul, Matrix.trace_sub]
    rw [Matrix.trace_mul_cycle B C A, Matrix.trace_mul_cycle B A C]
  · simp [OMA.S_mo_386620.omega]
  · unfold OMA.S_mo_386620.omega
    simp only [sub_mul, Matrix.trace_sub]
    rw [Matrix.trace_mul_cycle B A A, sub_self]
  · simp [Matrix.trace, Fin.sum_univ_three]
  · simp [Matrix.trace, Fin.sum_univ_three]
  · simp [Matrix.trace, Fin.sum_univ_three] <;> norm_num
  · simp [OMA.S_mo_386620.omega, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, Matrix.sub_apply] <;> norm_num
