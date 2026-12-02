import OMAStatements.S_mo_481875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481875.main := by
  set t := Real.sqrt 29 with htdef
  have ht : t ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hu : Real.sqrt ((5 + t) / 2) ^ 2 = (5 + t) / 2 := Real.sq_sqrt (by positivity)
  have hg12 : Real.sqrt ((5 + t) / 2) ^ (12 : ℤ) = ((5 + t) / 2) ^ 6 := by
    rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast, show (12 : ℕ) = 2 * 6 from rfl,
      pow_mul, hu]
  have hinv : (t - 5) / 2 = ((5 + t) / 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by linear_combination (1 / 4 : ℝ) * ht)
  have hgm : Real.sqrt ((5 + t) / 2) ^ (-12 : ℤ) = ((t - 5) / 2) ^ 6 := by
    rw [zpow_neg, hg12, hinv, inv_pow]
  rw [hg12, hgm]
  have hA : ((5 + t) / 2) ^ 2 = (27 + 5 * t) / 2 := by linear_combination (1 / 4 : ℝ) * ht
  have hB : ((t - 5) / 2) ^ 2 = (27 - 5 * t) / 2 := by linear_combination (1 / 4 : ℝ) * ht
  have h6 : ∀ x : ℝ, x ^ 6 = (x ^ 2) ^ 3 := fun x => by ring
  rw [h6 ((5 + t) / 2), h6 ((t - 5) / 2), hA, hB]
  have hs : ((27 + 5 * t) / 2) ^ 3 + ((27 - 5 * t) / 2) ^ 3 = 19602 := by
    linear_combination (4050 / 8 : ℝ) * ht
  rw [hs]
  norm_num
