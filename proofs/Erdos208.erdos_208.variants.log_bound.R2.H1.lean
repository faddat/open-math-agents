import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos208_erdos_208_variants_log_bound_R2.H1 := by
  rintro ⟨C, N, h⟩
  have hinf : (setOf Squarefree : Set ℕ).Infinite :=
    Nat.infinite_setOf_prime.mono (fun p hp => hp.prime.squarefree)
  have hmono : StrictMono Erdos208.erdos208.s := Nat.nth_strictMono hinf
  apply Asymptotics.IsBigO.of_bound ((C : ℝ) / Real.log 2)
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hN : N ≤ n := le_of_max_le_left hn
  have h1 : 1 ≤ n := le_of_max_le_right hn
  have hs1 : 1 ≤ Erdos208.erdos208.s n := le_trans h1 (hmono.id_le n)
  have hle : Erdos208.erdos208.s n ≤ Erdos208.erdos208.s (n + 1) :=
    hmono.monotone (Nat.le_succ n)
  have hlog0 : 0 ≤ Real.log (Erdos208.erdos208.s n) :=
    Real.log_nonneg (by exact_mod_cast hs1)
  have hle' : (Erdos208.erdos208.s n : ℝ) ≤ Erdos208.erdos208.s (n + 1) := by exact_mod_cast hle
  have hd0 : (0 : ℝ) ≤ (Erdos208.erdos208.s (n + 1) : ℝ) - Erdos208.erdos208.s n := by linarith
  rw [Real.norm_of_nonneg hd0, Real.norm_of_nonneg hlog0]
  have hb' : (Erdos208.erdos208.s (n + 1) : ℝ) ≤
      Erdos208.erdos208.s n + C * (Nat.log 2 (Erdos208.erdos208.s n) : ℝ) := by
    exact_mod_cast h n hN
  have hl := Real.natLog_le_logb (Erdos208.erdos208.s n) 2
  rw [Real.logb] at hl
  push_cast at hl
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : (C : ℝ) * (Nat.log 2 (Erdos208.erdos208.s n) : ℝ) ≤
      C * (Real.log (Erdos208.erdos208.s n) / Real.log 2) :=
    mul_le_mul_of_nonneg_left hl (by positivity)
  have e : (C : ℝ) / Real.log 2 * Real.log (Erdos208.erdos208.s n) =
      C * (Real.log (Erdos208.erdos208.s n) / Real.log 2) := by ring
  rw [e]
  linarith
