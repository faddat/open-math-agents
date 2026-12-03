import OMAStatements.S_mo_241877
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_241877.main := by
  intro M _ d hd
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · simp [OMA.S_mo_241877.coneD, hd, map_add, map_neg]
  · ext <;> simp [OMA.S_mo_241877.coneD, OMA.S_mo_241877.coneH]
  · simp [OMA.S_mo_241877.coneD]
