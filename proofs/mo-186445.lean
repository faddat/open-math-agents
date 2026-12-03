import OMAStatements.S_mo_186445
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_186445.main := by
  intro J hJ
  have key : ∀ k : Fin 3, J k k < 0 := by
    intro k
    have h := hJ (Pi.single k 1) (by
      intro h0
      have := congrFun h0 k
      simp at this)
    simp [Pi.single_apply, Finset.sum_ite_eq'] at h
    linarith
  simp only [Fin.sum_univ_three]
  linarith [key 0, key 1, key 2]
