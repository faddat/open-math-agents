import OMAStatements.S_mo_198982
import Mathlib

theorem OMA.rule90_aux (n : ℕ) :
    (∀ i : ℤ, (n : ℤ) < i → (OMA.S_mo_198982.rule90^[n] OMA.S_mo_198982.single) i = false) ∧
    (OMA.S_mo_198982.rule90^[n] OMA.S_mo_198982.single) n = true := by
  induction n with
  | zero =>
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [Function.iterate_zero, id, OMA.S_mo_198982.single]
      simp only [decide_eq_false_iff_not]
      omega
    · simp [OMA.S_mo_198982.single]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [OMA.S_mo_198982.rule90]
      rw [ih.1 (i - 1) (by push_cast at hi; omega), ih.1 (i + 1) (by push_cast at hi; omega)]
      rfl
    · simp only [OMA.S_mo_198982.rule90]
      have e1 : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
      have e2 : ((n + 1 : ℕ) : ℤ) + 1 > n := by push_cast; omega
      rw [e1, ih.2, ih.1 _ e2]
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_198982.main := by
  intro n hn h
  have := (OMA.rule90_aux n).2
  rw [h] at this
  simp [OMA.S_mo_198982.single] at this
  omega
