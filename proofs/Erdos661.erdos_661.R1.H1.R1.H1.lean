import OMAReductions.R_Erdos661_erdos_661_R1_H1_R1
import Mathlib

/-!
# Erdos661.erdos_661.R1.H1.R1.H1: a dyadic budget gives the real bound

Take k > 1/ε. Since n < 2^(Nat.log 2 n + 1), log n < Nat.log 2 n + 1, so the hypothesis gives
(k d √(log n))^2 ≤ n^2, hence d √(log n) ≤ n / k ≤ ε n.
-/

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R1_H1_R1.H1 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hkpos : 0 < k := by exact_mod_cast hk0
  have hkε : 1 ≤ ε * k := by
    rw [div_lt_iff₀ hε] at hk
    linarith
  refine ⟨k, hkpos, fun n d hn hb => ?_⟩
  set L := Nat.log 2 n + 1 with hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2L : n < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlogn : Real.log n < L := by
    have h1 : Real.log n < Real.log ((2 : ℝ) ^ L) :=
      Real.log_lt_log hn0 (by exact_mod_cast hn2L)
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have : (L : ℝ) * Real.log 2 ≤ L := by nlinarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    linarith
  have hlpos : 0 < Real.log n := Real.log_pos (by linarith)
  set s := Real.sqrt (Real.log n) with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hlpos
  have hs2 : s ^ 2 = Real.log n := Real.sq_sqrt hlpos.le
  have hR : ((k : ℝ) * d) ^ 2 * (L : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hb
  have hsq : ((k : ℝ) * d * s) ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [mul_pow, hs2]
    have : ((k : ℝ) * d) ^ 2 * Real.log n ≤ ((k : ℝ) * d) ^ 2 * L :=
      mul_le_mul_of_nonneg_left hlogn.le (by positivity)
    linarith
  have hkds : (k : ℝ) * d * s ≤ n := by
    have h0 : 0 ≤ (k : ℝ) * d * s := by positivity
    nlinarith
  rw [mul_div_assoc', le_div_iff₀ hspos]
  have hd0 : (0 : ℝ) ≤ d * s := by positivity
  nlinarith
