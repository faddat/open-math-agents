import OMAStatements.S_mo_433664
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  have h1 : Filter.Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) := by fun_prop
      have := hc.tendsto 0
      simp only [zero_mul, Real.sqrt_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos ht.1 (by linarith [ht.2])))
  have := h1.inv_tendsto_nhdsGT_zero
  refine this.congr fun t => ?_
  simp only [Pi.inv_apply, one_div]
