import OMAStatements.S_mo_401631
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  intro v
  have hv0 : v 0 = 1 := by
    show 1 / (1 + if 0 < Real.sin 0 then (1:ℝ) else 0) = 1
    simp
  have hev : ∀ᶠ x in nhdsWithin (0:ℝ) (Set.Ioi 0), (1/2 : ℝ) = v x := by
    have hI : Set.Ioo (0:ℝ) Real.pi ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT Real.pi_pos
    filter_upwards [hI] with x hx
    have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    show (1/2 : ℝ) = 1 / (1 + if 0 < Real.sin x then (1:ℝ) else 0)
    rw [if_pos hs]; norm_num
  have ht : Filter.Tendsto v (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (1/2:ℝ)) :=
    tendsto_const_nhds.congr' hev
  refine ⟨Real.lipschitzWith_sin, Real.abs_sin_le_one, hv0, ht, fun hc => ?_⟩
  have h2 : Filter.Tendsto v (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (v 0)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique h2 ht
  rw [hv0] at this; norm_num at this
