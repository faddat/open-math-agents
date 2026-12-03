import OMAStatements.S_mo_132093
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_132093.main := by
  refine ⟨fun _ _ _ _ => by ring, fun a b c d h => ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa using h 1 0 1 0
  · simpa using h 1 0 0 1
  · simpa using h 0 1 1 0
  · simpa using h 0 1 0 1
