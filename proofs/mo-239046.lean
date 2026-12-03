import OMAStatements.S_mo_239046
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_239046.main := by
  have key : ∀ r : ℝ, 0 < r → 2 * Real.sinh (r / 2) / Real.sinh r = (Real.cosh (r / 2))⁻¹ := by
    intro r hr
    have h1 : Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2) := by
      rw [← Real.sinh_two_mul]
      ring_nf
    have h2 : 0 < Real.sinh (r / 2) := Real.sinh_pos_iff.mpr (by linarith)
    have h3 : 0 < Real.cosh (r / 2) := Real.cosh_pos _
    rw [h1]
    field_simp
  have hc : Filter.Tendsto (fun r : ℝ => Real.cosh (r / 2)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨4 * b, fun a ha => ?_⟩
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp (a / 2), Real.exp_pos (-(a / 2))]
  have h4 := hc.inv_tendsto_atTop.pow 4
  rw [show ((0 : ℝ) ^ 4) = 0 by norm_num] at h4
  refine Filter.Tendsto.congr' ?_ h4
  filter_upwards [Filter.eventually_gt_atTop 0] with r hr
  rw [key r hr, Pi.inv_apply]
