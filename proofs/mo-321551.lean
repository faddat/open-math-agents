import OMAStatements.S_mo_321551
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hρ hmod x y z hxz
  have hle : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    le_inf (sup_le_sup_left inf_le_left x) (sup_le hxz inf_le_right)
  have e1 : x ⊓ (y ⊓ z) = x ⊓ y := by
    rw [← inf_assoc, inf_right_comm, inf_eq_left.2 hxz]
  have e2 : x ⊔ y ⊔ z = y ⊔ z := by
    rw [sup_assoc, sup_comm y z, ← sup_assoc, sup_eq_right.2 hxz]
  have h1 := hmod x (y ⊓ z)
  have h2 := hmod (x ⊔ y) z
  have h3 := hmod x y
  have h4 := hmod y z
  rw [e1] at h1
  rw [e2] at h2
  have heq : ρ (x ⊔ (y ⊓ z)) = ρ ((x ⊔ y) ⊓ z) := by linarith
  rcases lt_or_eq_of_le hle with hlt | h
  · exact absurd heq (ne_of_lt (hρ hlt))
  · exact h
