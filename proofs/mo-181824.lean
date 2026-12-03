import OMAStatements.S_mo_181824
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_181824.main := by
  intro a b hab
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
  have key : ∀ x, inner ℝ a x - inner ℝ b x = inner ℝ (a - b) x := fun x => (inner_sub_left a b x).symm
  have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr hd
  have hx : inner ℝ (a - b) (‖a - b‖⁻¹ • (a - b)) = ‖a - b‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  refine ⟨fun x => ⟨fun h => by linarith [key x], fun h => by linarith [key x]⟩,
    ⟨‖a - b‖⁻¹ • (a - b), norm_smul_inv_norm hd, by linarith [key (‖a - b‖⁻¹ • (a - b))]⟩,
    ⟨-(‖a - b‖⁻¹ • (a - b)), by rw [norm_neg]; exact norm_smul_inv_norm hd, ?_⟩⟩
  rw [inner_neg_right, inner_neg_right]
  have := key (‖a - b‖⁻¹ • (a - b))
  rw [hx] at this
  linarith
