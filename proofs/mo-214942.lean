import OMAStatements.S_mo_214942
import Mathlib
open Filter Topology Asymptotics in
theorem OMA.solution : type_of% @OMA.S_mo_214942.main := by
  intro t ht m
  have hb : 0 < 1 / (4 * t) := by positivity
  have hg : Tendsto (fun r : ℝ => r ^ (m:ℝ) * Real.exp (-(1 / (4 * t)) * r ^ 2)) atTop (𝓝 0) :=
    (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (m:ℝ)).trans_tendsto
      (by
        have := Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ) < 0) : Tendsto (fun x : ℝ => -(1/2) * x) atTop atBot)
        exact this)
  have hg2 := (hg.comp (tendsto_norm_cocompact_atTop (E := ℝ))).div_const (Real.sqrt (4 * Real.pi * t))
  rw [zero_div] at hg2
  refine hg2.congr (fun x => ?_)
  simp only [Function.comp, Real.norm_eq_abs]
  rw [Real.rpow_natCast, sq_abs]
  ring_nf
