import OMAStatements.S_mo_220359
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_220359.main := by
  refine ⟨fun u v h => ?_, fun u τ hu hτ => ?_⟩
  · have hu : u ≠ 0 := by
      rintro rfl
      simp at h
    have hn := Complex.normSq_pos.mpr hu
    refine ⟨hu, ?_, by field_simp⟩
    rw [Complex.div_im, ← sub_div]
    exact div_pos (by linarith) hn
  · refine ⟨?_, mul_div_cancel_left₀ τ hu⟩
    simp only [Complex.mul_im, Complex.mul_re]
    have hn := Complex.normSq_pos.mpr hu
    rw [Complex.normSq_apply] at hn
    nlinarith [mul_pos hn hτ]
