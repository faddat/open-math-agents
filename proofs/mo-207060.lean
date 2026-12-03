import OMAStatements.S_mo_207060
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_207060.main := by
  intro v ω p q hpq h1 h2
  have hc : crossProduct ω (p - q) = 0 := by
    rw [map_sub, eq_neg_of_add_eq_zero_right h1, eq_neg_of_add_eq_zero_right h2, sub_self]
  exact ⟨hc, fun hli => (crossProduct_ne_zero_iff_linearIndependent.mpr hli) hc⟩
