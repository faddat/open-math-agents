import OMAStatements.S_mo_485162

open OMA.S_mo_485162

lemma OMAH485162.hB (m : ℕ) : B (m + 1) = 2 * (2 * (m : ℚ) + 1) / ((m : ℚ) + 1) * B m := by
  have h := Nat.succ_mul_centralBinom_succ m
  simp only [Nat.centralBinom_eq_two_mul_choose] at h
  have hq : ((m : ℚ) + 1) * B (m + 1) = 2 * (2 * (m : ℚ) + 1) * B m := by
    unfold B
    exact_mod_cast h
  have hpos : ((m : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  linear_combination hq

theorem OMA.solution : type_of% @OMA.S_mo_485162.main := by
  refine ⟨fun n => ?_, fun n k => ?_⟩
  · rw [OMAH485162.hB (2 * n), OMAH485162.hB n]
    push_cast
    have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  · rw [OMAH485162.hB (n + k), OMAH485162.hB n]
    push_cast
    have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℚ) + k + 1) ≠ 0 := by positivity
    field_simp
    ring
