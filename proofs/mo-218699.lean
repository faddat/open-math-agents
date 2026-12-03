import OMAStatements.S_mo_218699
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  intro Q
  refine ⟨fun k => ?_, fun k => by ring⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hQ : Q.mulVec (fun _ => (1 : ℝ)) = (1 / 2 : ℝ) • (fun _ => 1) := by
      ext i; fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [pow_succ, ← Matrix.mulVec_mulVec, hQ, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
