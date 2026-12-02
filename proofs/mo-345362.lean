import OMAStatements.S_mo_345362
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_345362.main := by
  intro d hd E
  letI : MeasurableSpace C(E, E) := borel C(E, E)
  haveI : BorelSpace C(E, E) := ⟨rfl⟩
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let ν : Measure E := (volume : Measure E).restrict (Set.Icc 0 1)
  haveI : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.restrict_apply_univ]
    show (volume : Measure (Fin d → ℝ)) (Set.Icc 0 1) = 1
    rw [Real.volume_Icc_pi]; simp⟩
  have hν : ∀ c : E, ν {c} = 0 := fun c => by
    simp only [ν]
    rw [Measure.restrict_apply (measurableSet_singleton c)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton c)
  let κ : E → C(E, E) := ContinuousMap.const E
  have hκ : Measurable κ := ContinuousMap.continuous_const'.measurable
  refine ⟨ν.map κ, Measure.isProbabilityMeasure_map hκ.aemeasurable, ⟨fun f => ?_⟩, fun g => ?_⟩
  · rw [Measure.map_apply hκ (measurableSet_singleton f)]
    by_cases h : ∃ c, κ c = f
    · obtain ⟨c, rfl⟩ := h
      have : κ ⁻¹' {κ c} ⊆ {c} := by
        intro x hx
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
        have := congrArg (fun F : C(E, E) => F 0) hx
        simpa [κ] using this
      exact measure_mono_null this (hν c)
    · push Not at h
      have : κ ⁻¹' {f} = ∅ := by
        ext x; simp [h x]
      rw [this, measure_empty]
  · rw [Measure.map_map (ContinuousMap.continuous_precomp g).measurable hκ]
    rfl
