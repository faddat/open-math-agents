import OMAStatements.S_mo_335417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335417.main := by
  intro n x y next D
  refine ⟨⟨|D|, by push_cast; ring⟩, ?_⟩
  intro h
  have h3 : ((3 * |D| : ℤ) : ℚ) = 2 := by push_cast; linarith
  have h4 : (3 * |D| : ℤ) = 2 := by exact_mod_cast h3
  omega
