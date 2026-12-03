import OMAStatements.S_mo_445748
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A _ x y ht hdiv hne
  have h4 : y + y + y + y = x + x := by rw [hdiv]; abel
  exact ⟨by rw [← hdiv]; exact hne, by rw [h4, ht], fun hy => hne (by rw [hdiv, hy, add_zero])⟩
