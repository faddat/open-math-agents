import OMAStatements.S_mo_209974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209974.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    simp only [pow_zero, mul_one]
    have hn : ‖(2 / 3 : ℂ)‖ < 1 := by
      rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
      norm_num [abs_of_pos]
    have := hasSum_geometric_of_norm_lt_one hn
    rw [show (1 - 2 / 3 : ℂ)⁻¹ = 3 by norm_num] at this
    exact this
  · intro z hz
    exact hasSum_geometric_of_norm_lt_one hz
  · intro z hz
    exact (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.2 (Ne.symm hz))
  · have hr : ∀ k, OMA.S_mo_209974.row k (1 / 2) = 1 := by
      intro k
      simp only [OMA.S_mo_209974.row]
      have : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (1 / 2) ^ j = (1 / 2 + 1) ^ k := by
        rw [add_pow]
        apply Finset.sum_congr rfl
        intro j _
        simp only [one_pow, mul_one]
        ring
      rw [this, ← mul_pow]
      norm_num
    simp_rw [hr]
    intro hs
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)
