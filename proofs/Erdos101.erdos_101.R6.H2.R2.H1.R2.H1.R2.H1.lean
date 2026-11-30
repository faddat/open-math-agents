import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R2
import Mathlib

open EuclideanGeometry
open scoped Classical

namespace OMAProofR6R2

theorem fiber_le (U Q : Finset ℝ²) (f : ℝ² → ℝ²)
    (h4 : ∀ q ∈ Q, (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4)
    (hf : ∀ q ∈ Q, f q ∈ U ∧ q 1 = f q 0 * q 0 - f q 1) (a : ℝ²) :
    (Q.filter (fun q => f q = a)).card ≤ U.card := by
  have hex : ∀ q ∈ Q.filter (fun q => f q = a), ∃ b ∈ U, b ≠ a ∧ q 1 = b 0 * q 0 - b 1 := by
    intro q hq
    have hqQ := (Finset.mem_filter.mp hq).1
    have hc := h4 q hqQ
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (s := U.filter (fun b => q 1 = b 0 * q 0 - b 1)) (by omega) a
    exact ⟨b, (Finset.mem_filter.mp hb).1, hba, (Finset.mem_filter.mp hb).2⟩
  choose! g hgU hgne hgl using hex
  apply Finset.card_le_card_of_injOn g (fun q hq => hgU q hq)
  intro q hq q' hq' hgg
  have hqa := (Finset.mem_filter.mp hq).2
  have hqa' := (Finset.mem_filter.mp hq').2
  have l1 := (hf q (Finset.mem_filter.mp hq).1).2
  have l1' := (hf q' (Finset.mem_filter.mp hq').1).2
  rw [hqa] at l1
  rw [hqa'] at l1'
  have l2 := hgl q hq
  have l2' := hgl q' hq'
  have hne := hgne q hq
  rw [← hgg] at l2'
  set b := g q
  have h0 : a 0 ≠ b 0 := by
    intro h0
    apply hne
    ext i
    fin_cases i
    · exact h0.symm
    · simp only [Fin.mk_one, Fin.isValue]
      rw [h0] at l1
      linarith
  have hd : a 0 - b 0 ≠ 0 := sub_ne_zero.mpr h0
  have e0 : q 0 = q' 0 := by
    have k1 : (a 0 - b 0) * q 0 = a 1 - b 1 := by linarith
    have k2 : (a 0 - b 0) * q' 0 = a 1 - b 1 := by linarith
    exact mul_left_cancel₀ hd (k1.trans k2.symm)
  ext i
  fin_cases i
  · exact e0
  · simp only [Fin.mk_one, Fin.isValue]
    rw [l1, l1', e0]

end OMAProofR6R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R2.H1 := by
  intro η hη U Q f hQ h4 hf
  set T := U.filter (fun a => η / 2 * U.card ≤ ((Q.filter (fun q => f q = a)).card : ℝ)) with hT
  refine ⟨T, Finset.filter_subset _ _, ?_, fun a ha => (Finset.mem_filter.mp ha).2⟩
  have hsum : (Q.card : ℝ) = ∑ a ∈ U, ((Q.filter (fun q => f q = a)).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (fun q hq => (hf q hq).1)]
    push_cast
    rfl
  rw [← Finset.sum_filter_add_sum_filter_not U
    (fun a => η / 2 * U.card ≤ ((Q.filter (fun q => f q = a)).card : ℝ))] at hsum
  have s1 : ∑ a ∈ T, ((Q.filter (fun q => f q = a)).card : ℝ) ≤ T.card * (U.card : ℝ) := by
    calc ∑ a ∈ T, ((Q.filter (fun q => f q = a)).card : ℝ) ≤ ∑ a ∈ T, (U.card : ℝ) :=
          Finset.sum_le_sum (fun a _ => by exact_mod_cast OMAProofR6R2.fiber_le U Q f h4 hf a)
      _ = T.card * (U.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have s2 : ∑ a ∈ U.filter (fun a => ¬ (η / 2 * U.card ≤ ((Q.filter (fun q => f q = a)).card : ℝ))),
      ((Q.filter (fun q => f q = a)).card : ℝ) ≤ U.card * (η / 2 * U.card) := by
    calc _ ≤ ∑ a ∈ U.filter (fun a => ¬ (η / 2 * U.card ≤ ((Q.filter (fun q => f q = a)).card : ℝ))),
          (η / 2 * U.card) := Finset.sum_le_sum (fun a ha => le_of_lt (not_le.mp (Finset.mem_filter.mp ha).2))
      _ = (U.filter _).card * (η / 2 * U.card) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ U.card * (η / 2 * U.card) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Finset.card_filter_le _ _
  have hU0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hU0 with hU | hU
  · rw [← hU]; simp
  · have key : η * (U.card : ℝ) ^ 2 ≤ T.card * U.card + U.card * (η / 2 * U.card) := by
      linarith
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_right hcon hU]
