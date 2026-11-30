import OMAStatements.S_mo_351439
import Mathlib

open OMA.S_mo_351439

theorem OMA.solution : type_of% @OMA.S_mo_351439.main := by
  intro K _ g
  letI : LieRing (Matrix (Fin 3) (Fin 3) K) := LieRing.ofAssociativeRing
  let M : Fin 4 → Matrix (Fin 3) (Fin 3) K :=
    ![!![0, 1, 0; 0, 0, 1; 0, 0, 0], !![0, 1, 0; 0, 0, 0; 0, 0, 0],
      !![0, 0, 0; 1, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 0; 1, 0, 0]]
  let φ := FreeLieAlgebra.lift K M
  have hg : ∀ i, φ (g i) = M i := fun i => FreeLieAlgebra.lift_of_apply M i
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h' := congrArg φ h
  simp only [map_add, map_smul, LieHom.map_lie, hg, map_zero] at h'
  have e00 := congrFun (congrFun h' 0) 0
  have e11 := congrFun (congrFun h' 1) 1
  simp [M, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_three] at e00 e11
  constructor
  · linear_combination -e11 - e00
  · linear_combination e00
