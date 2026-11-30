import OMAReductions.R_OeisA34693_exists_k_stronger_R2
import Mathlib

-- Step OeisA34693.exists_k_stronger.R2.H1: the fourth-root bridge.

theorem OMA.solution : OMA.R_OeisA34693_exists_k_stronger_R2.H1 := by
  unfold OMA.R_OeisA34693_exists_k_stronger_R2.H1
  intro h n hn
  obtain ⟨k, hk, hp⟩ := h n hn
  refine ⟨k, ?_, hp⟩
  have hr : Real.nthRoot 4 ((n : ℕ) : ℝ) = ((n : ℕ) : ℝ) ^ (((4 : ℕ) : ℝ))⁻¹ := by
    simp only [Real.nthRoot]
    rw [if_pos (by decide : Even 4)]
  have hr0 : 0 ≤ Real.nthRoot 4 ((n : ℕ) : ℝ) := by rw [hr]; positivity
  have hr4 : (Real.nthRoot 4 ((n : ℕ) : ℝ)) ^ (4 : ℕ) = (n : ℝ) := by
    rw [hr]; exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  rcases k with _ | k
  · push_cast; positivity
  · simp only [Nat.add_sub_cancel] at hk
    have hkR : (k : ℝ) ^ 4 < (n : ℝ) ^ 3 := by exact_mod_cast hk
    have e : (n : ℝ) ^ 3 = ((Real.nthRoot 4 ((n : ℕ) : ℝ)) ^ 3) ^ 4 := by
      rw [← pow_mul, show 3 * 4 = 4 * 3 by rfl, pow_mul, hr4]
    rw [e] at hkR
    have hlt : (k : ℝ) < (Real.nthRoot 4 ((n : ℕ) : ℝ)) ^ 3 :=
      lt_of_pow_lt_pow_left₀ 4 (by positivity) hkR
    push_cast
    linarith
