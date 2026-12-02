import OMAStatements.S_mo_420032
import Mathlib

open OMA.S_mo_420032 

theorem OMA.solution : type_of% @OMA.S_mo_420032.main := by
  intro m n f h
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using h)
  exact ⟨i, j, hij, hf⟩
