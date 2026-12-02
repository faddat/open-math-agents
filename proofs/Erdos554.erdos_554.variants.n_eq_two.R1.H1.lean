import OMAReductions.R_Erdos554_erdos_554_variants_n_eq_two_R1
import Mathlib

open Filter SimpleGraph
open scoped Topology

theorem OMA.solution : OMA.R_Erdos554_erdos_554_variants_n_eq_two_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := h (⌈1 / ε⌉₊ + 1)
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hpos, hle⟩ := hK k hk
  have hb : (0 : ℝ) < (multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ) := by
    exact_mod_cast hpos
  have hle' : ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) * (multicolourGraphRamsey k (cycleGraph 5) : ℝ) ≤
      (multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ) := by
    exact_mod_cast hle
  have hM : 1 / ε < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (1 / ε)]
  have hεM : 1 < ε * ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hε] at hM
    linarith
  have ha0 : (0 : ℝ) ≤ (multicolourGraphRamsey k (cycleGraph 5) : ℝ) := Nat.cast_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ha0 hb.le), div_lt_iff₀ hb]
  rcases ha0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · calc (multicolourGraphRamsey k (cycleGraph 5) : ℝ)
        = 1 * (multicolourGraphRamsey k (cycleGraph 5) : ℝ) := by ring
      _ < (ε * ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ)) * (multicolourGraphRamsey k (cycleGraph 5) : ℝ) :=
          mul_lt_mul_of_pos_right hεM h0
      _ = ε * (((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) * (multicolourGraphRamsey k (cycleGraph 5) : ℝ)) := by
          ring
      _ ≤ ε * (multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ) :=
          mul_le_mul_of_nonneg_left hle' hε.le
