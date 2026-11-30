import OMAReductions.R_Erdos101_erdos_101_R13_H2_R3_H2_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R13.H2.R3.H2.R1.H2.R1.H1
-- Credit: @faddat

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R3_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R13_H2_R3_H2_R1_H2_R1.H1
  intro α M I w hα hM hI hw hsum
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hsplit := Finset.sum_filter_add_sum_filter_not I
    (fun i => (α / 2) * (M : ℝ) ≤ (w i : ℝ)) (fun i => (w i : ℝ))
  have h1 : ∑ i ∈ I.filter (fun i => (α / 2) * (M : ℝ) ≤ (w i : ℝ)), (w i : ℝ) ≤
      ((I.filter (fun i => (α / 2) * (M : ℝ) ≤ (w i : ℝ))).card : ℝ) * M := by
    have := Finset.sum_le_card_nsmul (I.filter (fun i => (α / 2) * (M : ℝ) ≤ (w i : ℝ)))
      (fun i => (w i : ℝ)) (M : ℝ)
      (fun i hi => by exact_mod_cast hw i (Finset.mem_filter.1 hi).1)
    simpa using this
  have h2 : ∑ i ∈ I.filter (fun i => ¬ ((α / 2) * (M : ℝ) ≤ (w i : ℝ))), (w i : ℝ) ≤
      (I.card : ℝ) * ((α / 2) * M) := by
    have := Finset.sum_le_card_nsmul (I.filter (fun i => ¬ ((α / 2) * (M : ℝ) ≤ (w i : ℝ))))
      (fun i => (w i : ℝ)) ((α / 2) * M)
      (fun i hi => (not_le.1 (Finset.mem_filter.1 hi).2).le)
    simp only [nsmul_eq_mul] at this
    refine this.trans ?_
    have hc : ((I.filter (fun i => ¬ ((α / 2) * (M : ℝ) ≤ (w i : ℝ)))).card : ℝ) ≤ I.card := by
      exact_mod_cast Finset.card_filter_le _ _
    have : 0 ≤ (α / 2) * (M : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right hc this
  have h3 : (I.card : ℝ) * ((α / 2) * M) ≤ (M : ℝ) ^ 2 * ((α / 2) * M) :=
    mul_le_mul_of_nonneg_right hI (by positivity)
  by_contra hc
  push_neg at hc
  have := mul_lt_mul_of_pos_right hc hMpos
  nlinarith
