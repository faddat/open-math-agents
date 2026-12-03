import OMAStatements.S_mo_81842
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_81842.main := by
  intro Ω _ μ t a w ht hae hw hew
  constructor
  · rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_mono_ae (hw.const_mul _) hew
    filter_upwards [hae] with x hx
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hx.2.1])) hx.2.2
  · apply MeasureTheory.integral_mono_ae hew hw
    filter_upwards [hae] with x hx
    have : Real.exp (-a x) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [hx.1])
    calc Real.exp (-a x) * w x ≤ 1 * w x := mul_le_mul_of_nonneg_right this hx.2.2
      _ = w x := one_mul _
