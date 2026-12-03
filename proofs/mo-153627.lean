import OMAStatements.S_mo_153627
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_153627.main := by
  intro α p
  have key : ∀ v : Option α → ℕ,
      p (v ∘ some) = (v none : ℤ) ↔ ((Poly.map some p - Poly.proj none : Poly (Option α))) v = 0 := by
    intro v
    simp [sub_eq_zero]
  exact ⟨(Poly.map some p - Poly.proj none : Poly (Option α)), key,
    Dioph.of_no_dummies _ ((Poly.map some p - Poly.proj none : Poly (Option α))) (fun v => key v)⟩
