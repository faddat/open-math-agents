import OMAStatements.S_mo_83482
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_83482.main := by
  refine ⟨fun t ht h => by simp at h; linarith, fun z h0 h1 δ hδ => ⟨δ/2, by linarith, by linarith, ?_⟩⟩
  rw [h1 _ (by linarith), h0]; norm_num
