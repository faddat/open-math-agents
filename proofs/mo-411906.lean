import OMAStatements.S_mo_411906
import Mathlib

open OMA.S_mo_411906

private noncomputable def Bm : Matrix (Fin 2) (Fin 3) ℂ :=
  Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1)

private theorem Bm00 : Bm 0 0 = 1 := by simp [Bm, Matrix.vecMulVec_apply]

private theorem Bm_rank : Bm.rank = 1 := by
  apply le_antisymm (Matrix.rank_vecMulVec_le _ _)
  rw [Nat.one_le_iff_ne_zero]
  intro h
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  have h2 := congrArg (fun f => f (Pi.single 0 1) 0) h
  simp only [Matrix.mulVecLin_apply, LinearMap.zero_apply, Pi.zero_apply] at h2
  rw [Matrix.mulVec_single_one] at h2
  simp [Matrix.col_apply, Matrix.vecMulVec_apply] at h2

theorem OMA.solution : type_of% @OMA.S_mo_411906.main := by
  intro h
  have hB : Bm ∈ cone := ⟨Bm, 1, Bm_rank, by simp⟩
  rw [← h] at hB
  simp only [proposed, Set.mem_ofPred_eq] at hB
  simp [Bm, Matrix.vecMulVec_apply] at hB
