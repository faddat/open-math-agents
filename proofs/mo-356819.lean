import OMAStatements.S_mo_356819
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356819.main := by
  intro p k a b c
  set M := OMA.S_mo_356819.upper p a b c with hM
  have e00 : M 0 0 = a := by simp [hM, OMA.S_mo_356819.upper]
  have e01 : M 0 1 = c := by simp [hM, OMA.S_mo_356819.upper]
  have e10 : M 1 0 = 0 := by simp [hM, OMA.S_mo_356819.upper]
  have e11 : M 1 1 = b := by simp [hM, OMA.S_mo_356819.upper]
  have key : ∀ k : ℕ, (M ^ k) 0 0 = a ^ k ∧ (M ^ k) 1 0 = 0 ∧ (M ^ k) 1 1 = b ^ k ∧
      (a - b) * (M ^ k) 0 1 = c * (a ^ k - b ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      rw [pow_succ]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11, h1, h2, h3]
      refine ⟨by ring, by ring, by ring, ?_⟩
      linear_combination b * h4
  exact ⟨(key k).1, (key k).2.2.2⟩
