import OMAReductions.R_Erdos535_erdos_535_variants_sunflower_strong_R3
import Mathlib

-- Step Erdos535.erdos_535.variants.sunflower_strong.R3.H1: the real-constant bridge.

theorem OMA.solution : OMA.R_Erdos535_erdos_535_variants_sunflower_strong_R3.H1 := by
  unfold OMA.R_Erdos535_erdos_535_variants_sunflower_strong_R3.H1
  intro h r hr
  obtain ⟨C, hC⟩ := h hr
  refine ⟨(C : ℝ) + 1, by positivity, fun k A hA hB => ?_⟩
  have h1 : A.card ≤ C ^ k := hC k A hA hB
  have h2 : (A.card : ℝ) ≤ (C : ℝ) ^ k := by exact_mod_cast h1
  exact h2.trans (pow_le_pow_left₀ (by positivity) (by linarith) k)
