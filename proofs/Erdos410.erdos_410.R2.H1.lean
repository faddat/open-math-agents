import OMAReductions.R_Erdos410_erdos_410_R2
import Mathlib

/-!
# Proof of `Erdos410.erdos_410.R2.H1`

Bridge: for `M = ⌈b⌉` and `k ≥ max K 1`, `M^k ≤ σ^[k](n)` gives
`(σ^[k] n)^(1/k) ≥ (M^k)^(1/k) = M ≥ b`.
-/

open ArithmeticFunction Filter in
theorem OMA.solution : OMA.R_Erdos410_erdos_410_R2.H1 := by
  intro h n hn
  rw [tendsto_atTop]
  intro b
  obtain ⟨K, hK⟩ := h n hn ⌈b⌉₊
  filter_upwards [eventually_ge_atTop (max K 1)] with k hk
  have hk1 : 1 ≤ k := le_of_max_le_right hk
  have h1 := hK k (le_of_max_le_left hk)
  have hR : ((⌈b⌉₊ : ℕ) : ℝ) ^ k ≤ (((sigma 1)^[k] n : ℕ) : ℝ) := by exact_mod_cast h1
  have hkR : (0:ℝ) < k := by exact_mod_cast hk1
  calc b ≤ ((⌈b⌉₊ : ℕ) : ℝ) := Nat.le_ceil b
    _ = (((⌈b⌉₊ : ℕ) : ℝ) ^ k) ^ (1 / (k : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hkR.ne',
          Real.rpow_one]
    _ ≤ (((sigma 1)^[k] n : ℕ) : ℝ) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hR (by positivity)
