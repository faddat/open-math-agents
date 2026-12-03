import OMAStatements.S_mo_121134
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_121134.main := by
  apply not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 1)
  · apply Asymptotics.IsBigO.of_bound 3
    have h1 : ∀ᶠ x in nhdsWithin (1:ℝ) {(1:ℝ)}ᶜ, x ∈ Set.Ioo (0:ℝ) 2 :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
    have h2 : ∀ᶠ x in nhdsWithin (1:ℝ) {(1:ℝ)}ᶜ, x ∈ ({(1:ℝ)}ᶜ : Set ℝ) := self_mem_nhdsWithin
    filter_upwards [h1, h2] with x hx hx1
    have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    have hp : 0 < 1 + x := by linarith [hx.1]
    have hq : 1 - x ^ 2 ≠ 0 := by
      have : 1 - x ^ 2 = -(x - 1) * (1 + x) := by ring
      rw [this]; exact mul_ne_zero (neg_ne_zero.mpr hne) hp.ne'
    have : (x - 1)⁻¹ = -(1 + x) * (1 / (1 - x ^ 2)) := by
      first | (field_simp; ring1) | ring1 | field_simp
    rw [this, norm_mul, norm_neg, Real.norm_of_nonneg hp.le]
    gcongr
    linarith [hx.2]
  · norm_num
  · rw [Set.uIcc_of_le (by norm_num)]; constructor <;> norm_num
