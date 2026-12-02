import OMAStatements.S_mo_243022
import Mathlib

open OMA.S_mo_243022

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243022.main) := by
  intro h
  let s : Semigroup Bool := { mul := fun _ _ => false, mul_assoc := fun _ _ _ => rfl }
  have := @h Bool s (fun _ _ => true) (fun _ _ _ => rfl) (fun _ _ => rfl) false false false
  exact absurd this (by decide)
