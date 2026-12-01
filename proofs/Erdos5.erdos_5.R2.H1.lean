import OMAReductions.R_Erdos5_erdos_5_R2
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos5_erdos_5_R2.H1 := by
  unfold OMA.R_Erdos5_erdos_5_R2.H1
  intro h C hC
  choose f hf1 hf2 using h C hC
  let n : ℕ → ℕ := fun i => Nat.rec (f 0 0) (fun j m => f (j + 1) (m + 1)) i
  have hn0 : n 0 = f 0 0 := rfl
  have hns : ∀ i, n (i + 1) = f (i + 1) (n i + 1) := fun i => rfl
  have hclose : ∀ i, |Erdos5.normalizedGap (n i) - C| < 1 / ((i : ℝ) + 1) := by
    intro i
    cases i with
    | zero => rw [hn0]; simpa using hf2 0 0
    | succ j => rw [hns]; exact_mod_cast hf2 (j + 1) (n j + 1)
  refine ⟨n, strictMono_nat_of_lt_succ (fun i => ?_), ?_⟩
  · rw [hns]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (hf1 _ _)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M, fun i hi => ?_⟩
    rw [Real.dist_eq]
    have h1 := hclose i
    have h2 : 1 / ((i : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (M : ℝ) ≤ i := by exact_mod_cast hi
      linarith
    linarith
