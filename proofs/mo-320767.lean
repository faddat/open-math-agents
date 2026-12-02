import OMAStatements.S_mo_320767
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_320767.main := by
  let W : OMA.S_mo_320767.Weight := ContinuousLinearMap.id ℝ (ℝ × ℝ)
  let P : OMA.S_mo_320767.Weight :=
    (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hW : ‖W‖ = 1 := ContinuousLinearMap.norm_id
  have hP : ‖P‖ = 1 := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
      simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.coe_snd', Prod.norm_def, norm_zero, one_mul]
      exact max_le (le_max_of_le_left (norm_nonneg _)) (le_max_right _ _)
    · have := P.le_opNorm (0, 1)
      simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.coe_snd', Prod.norm_def, norm_zero, norm_one] at this
      simpa using this
  refine ⟨W, (1 / 10 : ℝ) • W, (1 / 10 : ℝ) • P, (1, 0), hW, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Prod.norm_def]
  · rw [norm_smul, hW]; norm_num
  · rw [norm_smul, hW, hP]; norm_num
  · simp only [OMA.S_mo_320767.symmetricError, OMA.S_mo_320767.relu, W,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    norm_num [Prod.norm_def]
  · simp only [OMA.S_mo_320767.symmetricError, OMA.S_mo_320767.relu, W, P,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.coe_snd']
    norm_num [Prod.norm_def]
