import OMAStatements.S_mo_424042
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw h
  have s1 : ∑ i, (u i - v i) ^ 2 ≥ 0 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have s2 : ∑ i, (v i - w i) ^ 2 ≥ 0 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have s3 : ∑ i, (u i - w i) ^ 2 ≥ 0 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have key : ∑ i, (u i - v i) ^ 2 + ∑ i, (v i - w i) ^ 2 + ∑ i, (u i - w i) ^ 2
      = 3 * ∑ i, (u i) ^ 2 + 3 * ∑ i, (v i) ^ 2 + 3 * ∑ i, (w i) ^ 2 - ∑ i, (u i + v i + w i) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have k1 : ∑ i, (u i - v i) ^ 2 = 0 := by linarith
  have k2 : ∑ i, (v i - w i) ^ 2 = 0 := by linarith
  have z : ∀ x y : Fin n → ℝ, ∑ i, (x i - y i) ^ 2 = 0 → x = y := by
    intro x y hxy
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i - y i))).mp hxy i (Finset.mem_univ _)
    simpa [sub_eq_zero] using this
  exact ⟨z u v k1, z v w k2⟩
