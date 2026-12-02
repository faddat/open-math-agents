import OMAStatements.S_mo_377343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_377343.main := by
  intro n c x r hx hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hpos
    have hs : ∀ i ∈ Finset.univ, 0 ≤ (if 0 < c i then c i else 0) - c i * x i := by
      intro i _
      rcases hx i with h | h <;> rw [h] <;> split_ifs with hc <;> linarith
    have hsum : ∑ i, ((if 0 < c i then c i else 0) - c i * x i) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hr, hpos, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hs).1 hsum
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h0 i (Finset.mem_univ _)
      rw [if_pos hi] at this
      rcases hx i with h | h
      · rw [h] at this; linarith
      · exact h
    · have := h0 i (Finset.mem_univ _)
      rw [if_neg (by linarith)] at this
      rcases hx i with h | h
      · exact h
      · rw [h] at this; linarith
  · intro hneg
    have hs : ∀ i ∈ Finset.univ, 0 ≤ c i * x i - (if c i < 0 then c i else 0) := by
      intro i _
      rcases hx i with h | h <;> rw [h] <;> split_ifs with hc <;> linarith
    have hsum : ∑ i, (c i * x i - (if c i < 0 then c i else 0)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hr, hneg, sub_self]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hs).1 hsum
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h0 i (Finset.mem_univ _)
      rw [if_pos hi] at this
      rcases hx i with h | h
      · rw [h] at this; linarith
      · exact h
    · have := h0 i (Finset.mem_univ _)
      rw [if_neg (by linarith)] at this
      rcases hx i with h | h
      · exact h
      · rw [h] at this; linarith
  · intro h0 hc i hi
    have hs : ∀ j ∈ Finset.univ, 0 ≤ c j * x j := by
      intro j _
      rcases hx j with h | h <;> rw [h] <;> nlinarith [hc j]
    have := (Finset.sum_eq_zero_iff_of_nonneg hs).1 (hr.trans h0) i (Finset.mem_univ _)
    rcases hx i with h | h
    · exact h
    · rw [h] at this; linarith
  · intro h0 hc i hi
    have hs : ∀ j ∈ Finset.univ, c j * x j ≤ 0 := by
      intro j _
      rcases hx j with h | h <;> rw [h] <;> nlinarith [hc j]
    have := (Finset.sum_eq_zero_iff_of_nonpos hs).1 (hr.trans h0) i (Finset.mem_univ _)
    rcases hx i with h | h
    · exact h
    · rw [h] at this; linarith
