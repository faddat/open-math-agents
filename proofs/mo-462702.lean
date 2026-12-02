import OMAStatements.S_mo_462702
import Mathlib

open Matrix MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_462702.main := by
  let dA : MvPolynomial ((Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) ℚ :=
    X (Sum.inl 0, Sum.inl 0) * X (Sum.inl 1, Sum.inl 1) -
      X (Sum.inl 0, Sum.inl 1) * X (Sum.inl 1, Sum.inl 0)
  let dD : MvPolynomial ((Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) ℚ :=
    X (Sum.inr 0, Sum.inr 0) * X (Sum.inr 1, Sum.inr 1) -
      X (Sum.inr 0, Sum.inr 1) * X (Sum.inr 1, Sum.inr 0)
  have hA : IsHomogeneous dA 2 :=
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub
      ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
  have hD : IsHomogeneous dD 2 :=
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub
      ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))
  refine ⟨Matrix.diagonal ![dA, dD], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, hA, hD, isHomogeneous_zero]
  · intro A B D
    dsimp only
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.diagonal_map (by simp), Matrix.det_diagonal,
      Fin.prod_univ_two]
    simp [Matrix.det_fin_two, dA, dD, Matrix.fromBlocks]
