import OMAStatements.S_mo_109471
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_109471.main := by
  intro H _ _ b x c hb v
  have hb2 : ‖b‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have h1 : inner ℝ b v = c := by
    simp only [v]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  refine ⟨h1, fun hx => ?_⟩
  have h2 : inner ℝ v (x - v) = 0 := by
    rw [inner_sub_right]; simp only [v]
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
    field_simp; ring
  have := norm_add_sq_real v (x - v)
  have e : v + (x - v) = x := by abel
  rw [e] at this; rw [this, h2]; ring
