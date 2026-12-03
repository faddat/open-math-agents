import OMAStatements.S_mo_181767
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · intro v
    decide +revert +kernel
  · decide +kernel
  · unfold Pairwise; decide +kernel
