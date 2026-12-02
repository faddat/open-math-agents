import OMAStatements.S_mo_235845
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_235845.main := by
  intro α center radius hα hdist huniq r
  have hr : ((r : ℂ)) = algebraMap ℚ ℂ r := (eq_ratCast (algebraMap ℚ ℂ) r).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact IntermediateField.add_mem _ (IntermediateField.mem_adjoin_simple_self ℚ α)
      (by rw [hr]; exact IntermediateField.algebraMap_mem _ r)
  · rw [hr, minpoly.add_algebraMap α r]
  · rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  · simpa [dist_add_right] using hdist
  · intro z hz hq
    have h1 : aeval (z - (r : ℂ)) (minpoly ℚ α) = 0 := by
      rw [aeval_comp, map_sub, aeval_X, aeval_C, ← hr] at hq
      exact hq
    have h2 : dist (z - (r : ℂ)) center < radius := by
      have : dist (z - (r : ℂ)) center = dist z (center + (r : ℂ)) := by
        rw [dist_eq_norm, dist_eq_norm]; ring_nf
      rw [this]; exact hz
    have := huniq _ h2 h1
    rw [← this]; ring
