import OMAStatements.S_mo_410566
import Mathlib

open OMA.S_mo_410566 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_410566.main := by
  intro m A a12 a21 α hdet hblock v1
  haveI : Invertible A := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet)
  rw [blockA, det_fromBlocks₁₁] at hblock
  have hS : (Matrix.of fun _ _ => α - (replicateRow Unit a21 * ⅟A * replicateCol Unit a12) () () :
      Matrix Unit Unit ℝ) () () = 0 := by
    rcases mul_eq_zero.mp hblock with h | h
    · exact absurd h hdet
    · rw [det_unique] at h
      simpa using h
  simp only [of_apply] at hS
  have hC : (replicateRow Unit a21 * ⅟A * replicateCol Unit a12) () () = a21 ⬝ᵥ (⅟A *ᵥ a12) := by
    simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hC] at hS
  rw [blockA, fromBlocks_mulVec]
  constructor
  · intro h
    funext i
    have := congrFun h (Sum.inl i)
    simpa [Matrix.mulVec, dotProduct] using this
  · intro h
    have hv : v1 = -(⅟A *ᵥ a12) := by
      have h2 : A *ᵥ v1 = -a12 := eq_neg_of_add_eq_zero_left h
      have h3 : ⅟A *ᵥ (A *ᵥ v1) = ⅟A *ᵥ (-a12) := by rw [h2]
      rwa [mulVec_mulVec, invOf_mul_self, one_mulVec, mulVec_neg] at h3
    funext k
    rcases k with i | u
    · have := congrFun h i
      simpa [Matrix.mulVec, dotProduct] using this
    · simp only [Sum.elim_inr, Pi.add_apply, Pi.zero_apply]
      have e1 : (replicateRow Unit a21 *ᵥ (Sum.elim v1 (fun _ : Unit => (1 : ℝ)) ∘ Sum.inl)) u =
          a21 ⬝ᵥ v1 := by
        simp [Matrix.mulVec, dotProduct]
      have e2 : ((Matrix.of fun _ _ => α : Matrix Unit Unit ℝ) *ᵥ
          (Sum.elim v1 (fun _ : Unit => (1 : ℝ)) ∘ Sum.inr)) u = α := by
        simp [Matrix.mulVec, dotProduct]
      rw [e1, e2, hv, dotProduct_neg]
      linarith
