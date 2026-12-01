import OMAReductions.R_Andrica_andrica_conjecture_R3
import Mathlib

-- Step Andrica.andrica_conjecture.R3.H1: the square-root bridge.

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R3.H1 := by
  unfold OMA.R_Andrica_andrica_conjecture_R3.H1
  intro h n
  have hlt : n.nth Nat.Prime < (n + 1).nth Nat.Prime :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self n)
  set p := n.nth Nat.Prime with hp
  set q := (n + 1).nth Nat.Prime with hq
  have h1 := h n
  rw [← hp, ← hq] at h1
  have hR : (((q - p - 1 : ℕ) : ℝ)) ^ 2 < (2 * Real.sqrt p) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast (by norm_num; omega : (q - p - 1) ^ 2 < 4 * p) |>.trans_le' le_rfl
  have hd : ((q - p - 1 : ℕ) : ℝ) < 2 * Real.sqrt p :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hR
  have hcast : ((q - p - 1 : ℕ) : ℝ) = (q : ℝ) - p - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hd
  have hs : Real.sqrt q < Real.sqrt p + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
    nlinarith
  linarith
