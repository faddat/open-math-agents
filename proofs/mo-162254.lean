import OMAStatements.S_mo_162254
import Mathlib
open OMA.S_mo_162254
theorem OMA.solution : type_of% @OMA.S_mo_162254.main := by
  refine ⟨?_, fun i => ?_, ?_, ?_, fun i => ?_⟩
  · simp [jumpX, Fin.sum_univ_two]
  · fin_cases i <;> simp [jumpX, jumpK₁, jumpK₂, terminalV₁, terminalV₂] <;> norm_num
  · simp [Fin.sum_univ_two, terminalV₁, jumpX, jumpK₁]; norm_num
  · simp [Fin.sum_univ_two, terminalV₂, jumpX, jumpK₂]; norm_num
  · fin_cases i <;> simp [jumpX, jumpK₁, jumpK₂, terminalV₁, terminalV₂] <;> norm_num
