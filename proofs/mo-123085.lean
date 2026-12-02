import OMAStatements.S_mo_123085
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_123085.main := by
  intro n S R d hd hS hR l u
  have key : ∀ i, (R *ᵥ (diagonal d *ᵥ u)) i = (S *ᵥ u) i / d i := by
    intro i
    have hD : diagonal d *ᵥ u = fun j => d j * u j := funext fun j => mulVec_diagonal _ _ _
    rw [hD]
    simp only [mulVec, dotProduct, hR]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [(hd i).ne', (hd j).ne']
  rw [funext_iff, funext_iff]
  refine forall_congr' fun i => ?_
  rw [key]
  simp only [Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
  rw [div_eq_iff (hd i).ne']
  constructor <;> intro h <;> (rw [h]; ring)
