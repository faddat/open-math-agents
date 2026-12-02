import OMAStatements.S_mo_188769
import Mathlib

open Matrix OMA.S_mo_188769 in
theorem OMA.solution : type_of% @OMA.S_mo_188769.main := by
  have hD1 : D1ᵀ = D1 := by simp [D1]
  have hD2 : D2 = -D1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D1, D2, diagonal]
  constructor
  · obtain ⟨U, hU⟩ : ∃ U : Matrix.SpecialLinearGroup (Fin 3 ⊕ Fin 3) ℂ,
        (U : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) = fromBlocks 1 (-1) 0 1 :=
      ⟨⟨fromBlocks 1 (-1) 0 1, by simp [det_fromBlocks_zero₂₁]⟩, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W : Matrix.SpecialLinearGroup (Fin 3 ⊕ Fin 3) ℂ,
        (W : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) = fromBlocks 1 0 1 1 :=
      ⟨⟨fromBlocks 1 0 1 1, by simp [det_fromBlocks_zero₁₂]⟩, rfl⟩
    refine ⟨U * W * U, ?_⟩
    have ha : ((U * W * U : Matrix.SpecialLinearGroup (Fin 3 ⊕ Fin 3) ℂ) :
        Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) = fromBlocks 0 (-1) 1 0 := by
      simp only [Matrix.SpecialLinearGroup.coe_mul, hU, hW, fromBlocks_multiply]
      congr 1 <;> simp
    have hcomm : ((U * W * U : Matrix.SpecialLinearGroup (Fin 3 ⊕ Fin 3) ℂ) :
        Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) * drho D1 =
        drho D2 * ((U * W * U : Matrix.SpecialLinearGroup (Fin 3 ⊕ Fin 3) ℂ) :
        Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) := by
      rw [ha]
      simp only [drho, fromBlocks_multiply, hD1, hD2, transpose_neg]
      congr 1 <;> simp
    rw [hcomm, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  · rintro ⟨b, hb⟩
    simp only [rho, drho, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add] at hb
    have h11 := congrArg Matrix.toBlocks₁₁ hb
    simp only [toBlocks_fromBlocks₁₁] at h11
    have hdet := congrArg Matrix.det h11
    rw [det_mul, det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe] at hdet
    simp [D1, D2, det_diagonal, Fin.prod_univ_three] at hdet
    norm_num at hdet
