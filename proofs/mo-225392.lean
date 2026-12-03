import OMAStatements.S_mo_225392
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_225392.main := by
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · ext m
    simp only [Set.mem_inter_iff, OMA.S_mo_225392.upper, OMA.S_mo_225392.lower, OMA.S_mo_225392.torus,
      Set.mem_setOf_eq]
    tauto
  · intro h
    have h1 : (!![1, 1; 0, 1] : OMA.S_mo_225392.Mat) ∈ OMA.S_mo_225392.upper := by
      simp [OMA.S_mo_225392.upper, Matrix.det_fin_two_of]
    rw [h] at h1
    simp [OMA.S_mo_225392.lower] at h1
  · simp [OMA.S_mo_225392.upper, OMA.S_mo_225392.lower, Matrix.det_fin_two_of, ht]
