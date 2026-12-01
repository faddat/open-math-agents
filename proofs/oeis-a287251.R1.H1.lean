import OMAReductions.R_oeis_a287251_R1
import Mathlib

/-! Bridge: a bound by `C * (Nat.log 3 n)^k` gives a bound by `C * (Real.log n)^k`,
since `Nat.log 3 n ≤ Real.log n / Real.log 3 ≤ Real.log n` for `n ≥ 1`. -/

namespace OMA.A287251R1H1

theorem natLog3_le_log (n : ℕ) (hn : 1 ≤ n) : ((Nat.log 3 n : ℕ) : ℝ) ≤ Real.log n := by
  have hpow : (3 : ℝ) ^ (Nat.log 3 n) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 3 (by omega)
  have h3 : (1 : ℝ) < Real.log 3 := by
    have := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    linarith
  have hl : (Nat.log 3 n : ℝ) * Real.log 3 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have h0 : (0 : ℝ) ≤ Nat.log 3 n := Nat.cast_nonneg _
  nlinarith

theorem bridge (f : ℕ → ℕ)
    (h : ∃ k : ℕ, 0 < k ∧ ∃ C : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → f n ≤ C * Nat.log 3 n ^ k) :
    ∃ k : ℝ, 0 < k ∧ ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      (f n : ℝ) ≤ C * (Real.log n) ^ k := by
  obtain ⟨k, hk, C, N, hN⟩ := h
  refine ⟨k, by exact_mod_cast hk, C, max N 1, fun n hn he => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hb : (f n : ℝ) ≤ (C : ℝ) * ((Nat.log 3 n : ℕ) : ℝ) ^ k := by
    exact_mod_cast hN n (le_of_max_le_left hn) he
  rw [Real.rpow_natCast]
  calc (f n : ℝ) ≤ (C : ℝ) * ((Nat.log 3 n : ℕ) : ℝ) ^ k := hb
    _ ≤ (C : ℝ) * (Real.log n) ^ k := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg C)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (natLog3_le_log n hn1) k

end OMA.A287251R1H1

theorem OMA.solution : OMA.R_oeis_a287251_R1.H1 := by
  intro h
  exact OMA.A287251R1H1.bridge _ h
