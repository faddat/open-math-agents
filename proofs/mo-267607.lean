import OMAStatements.S_mo_267607
import Mathlib

open OMA.S_mo_267607


theorem OMA.solution : type_of% @OMA.S_mo_267607.main := by
  intro lam
  constructor
  · constructor
    · intro h
      have := h 1 1
      simp only [V] at this
      linarith
    · intro h x y
      simp only [V]
      nlinarith [sq_nonneg (x ^ 2 - y ^ 2), mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  · intro h M
    set t : ℝ := (|M| + 1) / (lam - 2) + 1 with ht
    have hl : 0 < lam - 2 := by linarith
    have ht1 : 1 ≤ t := by
      have : 0 ≤ (|M| + 1) / (lam - 2) := by positivity
      linarith
    have ht4 : t ≤ t ^ 4 := by
      have h2 : 1 ≤ t ^ 3 := one_le_pow₀ ht1
      nlinarith
    have hkey : (lam - 2) * t ≥ |M| + 1 := by
      rw [ht, mul_add, mul_div_cancel₀ _ hl.ne']
      linarith
    refine ⟨t, t, ?_⟩
    simp only [V]
    have : t ^ 4 + t ^ 4 - lam * t ^ 2 * t ^ 2 = -((lam - 2) * t ^ 4) := by ring
    rw [this]
    have h3 : (lam - 2) * t ≤ (lam - 2) * t ^ 4 := mul_le_mul_of_nonneg_left ht4 hl.le
    have := neg_abs_le M
    linarith
