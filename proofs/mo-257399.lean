import OMAStatements.S_mo_257399
import Mathlib

open Complex OMA.S_mo_257399 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) := by
  intro h
  have hq : -I / exp (Real.pi / 4 * I) = exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * I) := by
    rw [div_eq_iff (exp_ne_zero _), ← exp_add]
    have : ((-(3 * Real.pi / 4) : ℝ) : ℂ) * I + Real.pi / 4 * I = ((-(Real.pi / 2) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  have ha : arg (-I / exp (Real.pi / 4 * I)) = -(3 * Real.pi / 4) := by
    rw [hq, exp_mul_I, arg_cos_add_sin_mul_I]
    constructor <;> linarith [Real.pi_pos]
  unfold e at h
  rw [ha, abs_neg, abs_of_pos (by positivity)] at h
  have hp := Real.pi_gt_three
  field_simp at h
  nlinarith
