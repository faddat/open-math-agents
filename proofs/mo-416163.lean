import OMAStatements.S_mo_416163
import Mathlib
open OMA.S_mo_416163 in
theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by
  refine ⟨?_, ?_⟩
  · intro g a hg
    have h1 : hyper (act1 g a) = (Matrix.det g) ^ 2 * hyper a := by
      simp only [hyper, act1, Fin.sum_univ_two, Matrix.det_fin_two]; ring
    have h2 : hyper (act2 g a) = (Matrix.det g) ^ 2 * hyper a := by
      simp only [hyper, act2, Fin.sum_univ_two, Matrix.det_fin_two]; ring
    have h3 : hyper (act3 g a) = (Matrix.det g) ^ 2 * hyper a := by
      simp only [hyper, act3, Fin.sum_univ_two, Matrix.det_fin_two]; ring
    rw [h1, h2, h3, hg]
    simp
  · refine ⟨fun _ _ _ => 0, fun i j k => if i = j ∧ j = k then 1 else 0, ?_⟩
    simp [hyper]
