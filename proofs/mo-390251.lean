import OMAStatements.S_mo_390251
import Mathlib


open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390251.main) := by
  intro h
  have hnu : ∀ p : Polynomial ℚ, p.natDegree = 1 → ¬ IsUnit p := by
    intro p hp hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have h1 := h (X ^ 2 - 1) ⟨X - 1, X + 1, hnu _ (by compute_degree!), hnu _ (by compute_degree!),
    by ring⟩
  rw [sub_add_cancel, pow_two] at h1
  rcases h1.isUnit_or_isUnit rfl with hX | hX <;> exact Polynomial.not_isUnit_X hX
