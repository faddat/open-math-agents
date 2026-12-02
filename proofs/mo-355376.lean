import OMAStatements.S_mo_355376
import Mathlib
open scoped Matrix.Norms.Frobenius

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355376.main) := by
  intro h
  have key := h 1 Set.univ (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 1 one_ne_zero
    (fun x _ => hasFDerivWithinAt_const _ _ _)
    (fun x _ => hasFDerivWithinAt_const _ _ _)
    (by
      intro x _
      have h0 : OMA.S_mo_355376.hessianMatrix
          ((fun _ => (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) →L[ℝ] ℝ)) x) = 0 := by
        ext i j; simp [OMA.S_mo_355376.hessianMatrix]
      rw [h0]
      simp only [zero_add]
      norm_num
      exact Matrix.PosSemidef.one)
    0 (Set.mem_univ _)
  have h0 : OMA.S_mo_355376.hessianMatrix
      ((fun _ => (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) →L[ℝ] ℝ)) (0 : Fin 1 → ℝ)) = 0 := by
    ext i j; simp [OMA.S_mo_355376.hessianMatrix]
  rw [h0, norm_zero] at key
  norm_num at key
