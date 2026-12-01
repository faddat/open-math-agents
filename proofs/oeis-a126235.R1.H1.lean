import OMAReductions.R_oeis_a126235_R1
import Mathlib

/-!
# Proof of `oeis-a126235.R1.H1`

Bridge: for `r = 2(n+1)/3 ≥ 1`, `⌊logb 2 r⌋ = Int.log 2 r = Nat.log 2 ⌊r⌋₊` and
`⌊2(n+1)/3⌋₊ = 2(n+1)/3` (natural division).
-/

theorem OMA.solution : OMA.R_oeis_a126235_R1.H1 := by
  intro h n hn
  obtain ⟨h1, h2⟩ := h n hn
  refine ⟨h1, fun T hT => ?_⟩
  rw [h2 T hT]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hge : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1) / 3 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hr : (2 * ((n : ℝ) + 1) / 3) = (((2 * (n + 1) : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) := by
    push_cast
    ring
  have key := Real.floor_logb_natCast (b := 2) (r := 2 * ((n : ℝ) + 1) / 3) (by positivity)
  push_cast at key
  rw [key, Int.log_of_one_le_right _ hge, hr, Nat.floor_div_eq_div]
