import OMAReductions.R_Erdos950_erdos_950_variants_weaker_pi_R2
import Mathlib

/-!
# Proof of `Erdos950.erdos_950.variants.weaker_pi.R2.H1`

Bridge: given `ε > 0` pick `j` with `1/(j+1) < ε`. The integer bound for `j+1` gives
`π x < π y + π (x - y) / (j+1) ≤ π y + ε π (x - y)`.
-/

open Filter in
open scoped Nat.Prime in
theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2.H1 := by
  intro h ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [h (j + 1) (Nat.succ_pos j)] with x hx
  obtain ⟨y, hy, hlt⟩ := hx
  refine ⟨y, hy, ?_⟩
  have hR : ((j + 1 : ℕ) : ℝ) * (π x : ℝ) < ((j + 1 : ℕ) : ℝ) * (π y : ℝ) + (π (x - y) : ℝ) := by
    exact_mod_cast hlt
  push_cast at hR
  have h0 : (0 : ℝ) ≤ (π (x - y) : ℝ) := Nat.cast_nonneg _
  have hk' : 1 < ε * ((j : ℝ) + 1) := by
    rw [div_lt_iff₀ (by positivity)] at hj
    linarith
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hk'.le) h0]
