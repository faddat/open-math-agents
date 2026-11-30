import OMAReductions.R_mo_100816_R1
import Mathlib

-- Step mo-100816.R1.H1: eventual bounds for every base give the little-o statement.

open OMA.S_mo_100816 Filter Asymptotics

theorem OMA.solution : OMA.R_mo_100816_R1.H1 := by
  unfold OMA.R_mo_100816_R1.H1
  intro h k
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set m : ℕ := ⌈1 / c⌉₊ + 1 with hmdef
  have hm1 : (1 : ℝ) ≤ m := by rw [hmdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈1 / c⌉₊]
  have hcm : 1 ≤ c * m := by
    have h1 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) = (⌈1 / c⌉₊ : ℝ) + 1 := by rw [hmdef]; push_cast; ring
    have h3 : 1 / c * c = 1 := by field_simp
    nlinarith
  obtain ⟨M, hM⟩ := h (k * m)
  rw [Filter.eventually_atTop]
  refine ⟨max M 1, fun n hn => ?_⟩
  have hb := hM n (le_trans (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hmn : (m : ℝ) ≤ (m : ℝ) ^ n := by
    calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (m : ℝ) ^ n := pow_le_pow_right₀ hm1 hn1
  have hk0 : (0 : ℝ) ≤ (k : ℝ) ^ n := by positivity
  have hprod : ((k * m : ℕ) : ℝ) ^ n = (k : ℝ) ^ n * (m : ℝ) ^ n := by push_cast; rw [mul_pow]
  rw [hprod] at hb
  have h1 : (k : ℝ) ^ n * m ≤ ((A n).ncard : ℝ) := le_trans (mul_le_mul_of_nonneg_left hmn hk0) hb
  nlinarith
