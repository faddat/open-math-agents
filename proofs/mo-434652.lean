import OMAStatements.S_mo_434652
import Mathlib

open MeasureTheory ProbabilityTheory unitInterval in
theorem OMA.solution : type_of% @OMA.S_mo_434652.main := by
  intro Y _ _ _ K _
  obtain ⟨g, hg, hmap⟩ := MeasureTheory.Measure.exists_measurable_map_eq (K ∘ₘ (volume : Measure I))
  refine ⟨g, hg, fun e he ⟨C, hC⟩ => ?_⟩
  have hint : Integrable e (K ∘ₘ (volume : Measure I)) :=
    Integrable.of_bound he.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have h1 : (∫ u : I, e (g u)) = ∫ y, e y ∂(K ∘ₘ (volume : Measure I)) := by
    rw [← hmap, integral_map hg.aemeasurable he.aestronglyMeasurable]
  rw [h1]
  rw [Measure.comp_eq_comp_const_apply] at hint ⊢
  rw [ProbabilityTheory.Kernel.integral_comp hint]
  simp
