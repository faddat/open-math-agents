import OMAReductions.R_oeis_a201598_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a201598_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C, fun p q hp hq hpq hr => ?_⟩
  have h1 := hC p q hp hq hpq hr
  have hk : (Nat.log 3 p : ℝ) ≤ Real.log p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0
      simp
    · have hpow : 3 ^ Nat.log 3 p ≤ p := Nat.pow_log_le_self 3 h0.ne'
      have h3p : ((3:ℝ)) ^ (Nat.log 3 p) ≤ p := by exact_mod_cast hpow
      have hl := Real.log_le_log (by positivity) h3p
      rw [Real.log_pow] at hl
      have h3 : (1:ℝ) < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have := Real.exp_one_lt_d9
        norm_num at this ⊢
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 3 p)]
  have hk4 : (Nat.log 3 p : ℝ) ^ 4 ≤ Real.log p ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hk 4
  have hcast : ((q - p : ℕ) : ℝ) ≤ (C : ℝ) * (Nat.log 3 p : ℝ) ^ 4 := by exact_mod_cast h1
  rw [Nat.cast_sub hpq.le] at hcast
  calc (q : ℝ) - p ≤ (C : ℝ) * (Nat.log 3 p : ℝ) ^ 4 := hcast
    _ ≤ C * Real.log p ^ 4 := mul_le_mul_of_nonneg_left hk4 (Nat.cast_nonneg C)
