import OMAStatements.S_mo_159093
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_159093.main := by
  intro K fs f hL hT
  refine ⟨LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_, ?_⟩
  · have h := ((hT x hx).dist (hT y hy))
    exact le_of_tendsto' h fun n => (hL n).1.dist_le_mul x hx y hy
  · have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
    have := hT 0 h0
    simp only [fun n => (hL n).2] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
