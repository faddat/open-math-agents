import OMAStatements.S_mo_267503
import Mathlib

open OMA.S_mo_267503


theorem OMA.solution : type_of% @OMA.S_mo_267503.main := by
  refine ⟨?_, fun h => ?_⟩
  · have h1 := (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two
    have h2 := (summable_nat_add_iff 1).mpr h1
    simpa [one_div] using h2
  · have h1 := h.tendsto_atTop_zero
    have h2 := (tendsto_natCast_div_add_atTop (1:ℝ)).pow 2
    have := tendsto_nhds_unique h1 h2
    norm_num at this
