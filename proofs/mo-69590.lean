import OMAStatements.S_mo_69590
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by
  refine ⟨Measure.dirac 0, inferInstance, ?_⟩
  rintro ⟨f, ν, hf, hν, hmap⟩
  have h1 : (Measure.dirac (0 : ℝ)).map f = Measure.dirac (hf.mk f 0) := by
    rw [Measure.map_congr hf.ae_eq_mk, Measure.map_dirac' hf.measurable_mk]
  rw [h1] at hmap
  subst hmap
  have h0 : ((volume : Measure ℝ).comap Subtype.val) {hf.mk f 0} = 0 := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    simp
  have := hν h0
  simp at this
