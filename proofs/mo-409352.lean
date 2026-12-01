import OMAStatements.S_mo_409352
import Mathlib

/-!
The punctured line `M = ℝ \ {0}` is open, but for every `r > 0` the inflation `D_r(M)` is the
whole line, whose erosion is again the whole line and so contains `0 ∉ M`.
-/

namespace OMA.S_mo_409352.Proof

open OMA.S_mo_409352

theorem inflate_punctured (r : ℝ) (hr : 0 < r) :
    inflate r ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) = Set.univ := by
  ext y
  simp only [Set.mem_univ, iff_true]
  unfold inflate
  simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff, Metric.mem_closedBall]
  by_cases hy : y = 0
  · refine ⟨EuclideanSpace.single 0 r, ?_, ?_⟩
    · intro h
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
      simp at this
      exact hr.ne' this
    · subst hy
      rw [dist_zero_left, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos hr]
  · exact ⟨y, hy, by simp [hr.le]⟩

end OMA.S_mo_409352.Proof

open OMA.S_mo_409352 OMA.S_mo_409352.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_409352.main := by
  refine ⟨1, {0}ᶜ, isOpen_compl_singleton, ?_⟩
  rintro ⟨r, hr, h1, -⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ erode r (inflate r {0}ᶜ) := by
    rw [inflate_punctured r hr]
    intro x _
    trivial
  rw [h1] at h0
  exact h0 rfl
