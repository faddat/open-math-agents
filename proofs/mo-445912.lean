import OMAStatements.S_mo_445912
import Mathlib

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_445912.main := by
  intro V _ _ T hT
  have part1 : ∀ (a b : ℝ) (x y : V), T x = a • x - b • y → T y = a • y + b • x →
      (x, y) ≠ (0, 0) → b = 0 := by
    intro a b x y hx hy hne
    have h := hT x y
    rw [hx, hy] at h
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at h
    have hpos : 0 < ⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      by_cases hx0 : x = 0
      · have hy0 : y ≠ 0 := fun hy0 => hne (by rw [hx0, hy0])
        have := norm_pos_iff.2 hy0
        nlinarith [sq_nonneg ‖x‖, pow_pos this 2]
      · have := norm_pos_iff.2 hx0
        nlinarith [sq_nonneg ‖y‖, pow_pos this 2]
    have hb : b * (⟪x, x⟫_ℝ + ⟪y, y⟫_ℝ) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 hb with hb | hb
    · exact hb
    · linarith
  refine ⟨part1, fun a b => ⟨?_, ?_⟩⟩
  · rintro ⟨x, y, hne, hx, hy⟩
    have hb := part1 a b x y hx hy hne
    subst hb
    simp only [zero_smul, sub_zero, add_zero] at hx hy
    refine ⟨rfl, ?_⟩
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := fun hy0 => hne (by rw [hx0, hy0])
      exact ⟨y, hy0, hy⟩
    · exact ⟨x, hx0, hx⟩
  · rintro ⟨rfl, v, hv, hTv⟩
    exact ⟨v, 0, fun h => hv (Prod.mk.inj h).1, by simp [hTv], by simp⟩
