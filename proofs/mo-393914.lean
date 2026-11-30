import OMAStatements.S_mo_393914

open Topology TopologicalSpace Filter

namespace OMA.S_mo_393914

/-- The sup-norm embedding of `C_c(ℕ)` into bounded continuous functions, as a linear map. -/
noncomputable def phi : Cc ℕ →ₗ[ℂ] BoundedContinuousFunction ℕ ℂ where
  toFun f := f.toBoundedContinuousFunction
  map_add' := by intro f g; ext x; rfl
  map_smul' := by intro c f; ext x; rfl

/-- The sup-norm topology on `C_c(ℕ)`. -/
noncomputable def supTop : TopologicalSpace (Cc ℕ) :=
  induced phi inferInstance

/-- Twice the indicator of `{n}`. -/
noncomputable def bump (n : ℕ) : Cc ℕ where
  toFun m := if m = n then 2 else 0
  continuous_toFun := continuous_of_discreteTopology
  hasCompactSupport' := by
    refine HasCompactSupport.intro (isCompact_singleton (x := n)) ?_
    intro x hx
    have : x ≠ n := by simpa using hx
    simp [this]

lemma bump_apply (n m : ℕ) : bump n m = if m = n then 2 else 0 := rfl

lemma limTop_le_supTop : limTop ℕ ≤ supTop := by
  refine sInf_le ⟨?_, ?_, ?_, ?_⟩
  · refine iSup_le fun K => ?_
    rw [coinduced_le_iff_le_induced]
    unfold supTop
    rw [induced_compose]
    exact le_of_eq rfl
  · exact topologicalAddGroup_induced phi
  · exact continuousSMul_induced phi
  · exact LocallyConvexSpace.induced (phi.restrictScalars ℝ)

lemma tendsto_bump_coTop : Tendsto bump atTop (@nhds _ (coTop ℕ) 0) := by
  unfold coTop
  rw [nhds_induced, tendsto_comap_iff, ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  have hfin : K.Finite := hK.finite_of_discrete
  obtain ⟨N, hN⟩ := hfin.bddAbove
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop N] with n hn x hx
  have hxN : x ≤ N := hN hx
  have hne : x ≠ n := by omega
  have : (bump n) x = 0 := by rw [bump_apply]; simp [hne]
  simpa [this] using hε

end OMA.S_mo_393914

open OMA.S_mo_393914 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393914.main) := by
  intro h
  have h1 := h ℕ
  have t1 : Tendsto bump atTop (@nhds _ (limTop ℕ) 0) := by
    rw [h1]; exact tendsto_bump_coTop
  have t2 : Tendsto bump atTop (@nhds _ supTop 0) :=
    t1.mono_right (nhds_mono limTop_le_supTop)
  unfold supTop at t2
  rw [nhds_induced, tendsto_comap_iff, map_zero] at t2
  rw [Metric.tendsto_atTop] at t2
  obtain ⟨N, hN⟩ := t2 1 one_pos
  have h2 := hN N le_rfl
  rw [dist_zero_right] at h2
  have h3 : ‖(phi (bump N)) N‖ ≤ ‖phi (bump N)‖ :=
    BoundedContinuousFunction.norm_coe_le_norm _ N
  have h4 : (phi (bump N)) N = 2 := by
    change bump N N = 2
    rw [bump_apply]; simp
  rw [h4] at h3
  have h5 : ‖phi (bump N)‖ < 1 := h2
  norm_num at h3
  linarith
