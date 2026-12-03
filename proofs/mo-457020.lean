import OMAStatements.S_mo_457020
import Mathlib

open OMA.S_mo_457020


theorem OMA.solution : type_of% @OMA.S_mo_457020.main := by
  intro k hint
  set C : ℝ := 2 * 2^(2*k+1) with hC
  have hC0 : 0 ≤ C := by positivity
  have hCq : C * (1/2:ℝ)^(2*k+1) = 2 := by rw [hC, mul_assoc, ← mul_pow]; norm_num
  have hg : IntervalIntegrable (fun r : ℝ => (r - 1)⁻¹) MeasureTheory.volume (1/2) 1 := by
    refine (hint.const_mul C).mono_fun' ((measurable_id.sub_const 1).inv.aestronglyMeasurable) ?_
    rw [Set.uIoc_of_le (by norm_num)]
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun r hr => ?_)
    obtain ⟨h1, h2⟩ := hr
    show ‖(r - 1)⁻¹‖ ≤ C * (r^(2*k+1)/(1-r^2))
    rcases h2.lt_or_eq with h2 | h2
    · have h1r : 0 < 1 - r := by linarith
      have hden : 0 < 1 - r^2 := by nlinarith
      rw [Real.norm_eq_abs, abs_inv, abs_of_neg (by linarith : r - 1 < 0), neg_sub]
      have hpow : (1/2:ℝ)^(2*k+1) ≤ r^(2*k+1) := pow_le_pow_left₀ (by norm_num) h1.le _
      have hCP : 2 ≤ C * r^(2*k+1) := by
        have := mul_le_mul_of_nonneg_left hpow hC0
        linarith
      rw [← one_div, div_le_iff₀ h1r, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hden]
      nlinarith [mul_le_mul_of_nonneg_right hCP h1r.le, sq_nonneg (1-r)]
    · subst h2; simp
  rcases intervalIntegrable_sub_inv_iff.mp hg with h | h
  · norm_num at h
  · exact h Set.right_mem_uIcc
