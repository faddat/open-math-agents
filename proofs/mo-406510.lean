import OMAStatements.S_mo_406510
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_406510.main := by
  intro _ μ _
  have h : ∀ U : Matrix.unitaryGroup (Fin 1) ℂ, ‖Matrix.trace (U : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    intro U
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) 0) 0
    rw [Matrix.trace_fin_one]
    simp [Matrix.mul_apply] at h1
    have h2 : (‖(U : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ : ℂ) ^ 2 = 1 := by
      rw [← Complex.conj_mul']; exact h1
    have h3 : ‖(U : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ ^ 2 = 1 := by exact_mod_cast h2
    nlinarith [norm_nonneg ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0)]
  simp [h]
