import OMAStatements.S_mo_468450
import Mathlib


open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_468450.main := by
  intro C _ X Y g hg
  refine ⟨g X (𝟙 X), ?_, ?_⟩
  · intro Z h
    have := hg h (𝟙 X)
    rwa [Category.comp_id] at this
  · intro f hf
    have := hf X (𝟙 X)
    rw [Category.id_comp] at this
    exact this.symm
