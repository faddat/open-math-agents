import OMAReductions.R_Erdos657_erdos_657_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos657_erdos_657_R2.H1 := by
  intro h
  choose N hN using h
  let g : ℕ → ℕ := fun n => ((Finset.range (n + 1)).filter (fun K => N K ≤ n)).sup id
  refine ⟨fun n => (g n : ℝ), ?_, ?_⟩
  · apply tendsto_natCast_atTop_iff.mpr
    rw [Filter.tendsto_atTop_atTop]
    intro K
    refine ⟨max K (N K), fun n hn => ?_⟩
    have hmem : K ∈ (Finset.range (n + 1)).filter (fun K => N K ≤ n) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, le_of_max_le_right hn⟩
    exact Finset.le_sup (f := id) hmem
  · intro n A hA hiso
    by_cases he : ((Finset.range (n + 1)).filter (fun K => N K ≤ n)).Nonempty
    · obtain ⟨K, hK, hKe⟩ := Finset.exists_mem_eq_sup _ he id
      have hK' := (Finset.mem_filter.mp hK).2
      have := hN K n hK' A hA hiso
      show ((g n : ℕ) : ℝ) * (n : ℝ) ≤ _
      have hg : g n = K := hKe
      rw [hg]
      exact_mod_cast this
    · rw [Finset.not_nonempty_iff_eq_empty] at he
      have hg : g n = 0 := by
        show ((Finset.range (n + 1)).filter (fun K => N K ≤ n)).sup id = 0
        rw [he]; rfl
      show ((g n : ℕ) : ℝ) * (n : ℝ) ≤ _
      rw [hg]
      simp
