import OMAStatements.S_mo_410494
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_410494.main := by
  intro u a r h
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  have ha0 : 0 < a := by simp only [a]; positivity
  have hac : a * Real.cosh u ^ 2 = 1 := by simp only [a]; field_simp
  have hc2 : Real.cosh u ^ 2 = Real.sinh u ^ 2 + 1 := Real.cosh_sq u
  simp only [r, h]
  refine ⟨ha0, by positivity, ?_, ?_, ?_⟩
  · linear_combination (-(a ^ 2 * Real.cosh u ^ 2)) * hc2 + (a * Real.cosh u ^ 2 + 1) * hac
  · exact mul_div_cancel_left₀ _ (by positivity)
  · have := ((Real.hasDerivAt_cosh (a * u / a)).comp (a * u) ((hasDerivAt_id (a * u)).div_const a)).const_mul a
    refine this.congr_deriv ?_
    rw [mul_div_cancel_left₀ u ha0.ne']
    field_simp
