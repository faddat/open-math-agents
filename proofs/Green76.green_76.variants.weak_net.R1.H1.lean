import OMAReductions.R_Green76_green_76_variants_weak_net_R1
import Mathlib

open scoped Finset

theorem OMA.solution : OMA.R_Green76_green_76_variants_weak_net_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C, fun k hk A => ?_⟩
  obtain ⟨A', h1, h2⟩ := hC k hk A
  refine ⟨A', ?_, h2⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hk']
  have : ((k * #A' : ℕ) : ℝ) ≤ ((C * #A : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at this
  linarith
