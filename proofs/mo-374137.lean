import OMAStatements.S_mo_374137
import Mathlib

open OMA.S_mo_374137

namespace OMA.P_mo_374137

lemma rel (a b c d : ℂ) : c • w a b c d 0 + d • w a b c d 1 - a • w a b c d 2 - b • w a b c d 3 = 0 := by
  funext k; fin_cases k <;> simp [w] <;> ring

lemma span_eq_c (a b c d : ℂ) (hc : c ≠ 0) :
    Submodule.span ℂ (Set.range (w a b c d)) =
      Submodule.span ℂ (Set.range ![w a b c d 1, w a b c d 2, w a b c d 3]) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : w a b c d 1 ∈ Submodule.span ℂ (Set.range ![w a b c d 1, w a b c d 2, w a b c d 3]) :=
      Submodule.subset_span ⟨0, rfl⟩
    have h2 : w a b c d 2 ∈ Submodule.span ℂ (Set.range ![w a b c d 1, w a b c d 2, w a b c d 3]) :=
      Submodule.subset_span ⟨1, rfl⟩
    have h3 : w a b c d 3 ∈ Submodule.span ℂ (Set.range ![w a b c d 1, w a b c d 2, w a b c d 3]) :=
      Submodule.subset_span ⟨2, rfl⟩
    fin_cases i
    · have e : w a b c d 0 = c⁻¹ • (a • w a b c d 2 + b • w a b c d 3 - d • w a b c d 1) := by
        funext k; fin_cases k <;> simp [w] <;> field_simp <;> simp
      show w a b c d 0 ∈ _
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ h2) (Submodule.smul_mem _ _ h3)) (Submodule.smul_mem _ _ h1))
    · exact h1
    · exact h2
    · exact h3
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩

lemma span_eq_d (a b c d : ℂ) (hd : d ≠ 0) :
    Submodule.span ℂ (Set.range (w a b c d)) =
      Submodule.span ℂ (Set.range ![w a b c d 0, w a b c d 2, w a b c d 3]) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h0 : w a b c d 0 ∈ Submodule.span ℂ (Set.range ![w a b c d 0, w a b c d 2, w a b c d 3]) :=
      Submodule.subset_span ⟨0, rfl⟩
    have h2 : w a b c d 2 ∈ Submodule.span ℂ (Set.range ![w a b c d 0, w a b c d 2, w a b c d 3]) :=
      Submodule.subset_span ⟨1, rfl⟩
    have h3 : w a b c d 3 ∈ Submodule.span ℂ (Set.range ![w a b c d 0, w a b c d 2, w a b c d 3]) :=
      Submodule.subset_span ⟨2, rfl⟩
    fin_cases i
    · exact h0
    · have e : w a b c d 1 = d⁻¹ • (a • w a b c d 2 + b • w a b c d 3 - c • w a b c d 0) := by
        funext k; fin_cases k <;> simp [w] <;> field_simp <;> simp
      show w a b c d 1 ∈ _
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ h2) (Submodule.smul_mem _ _ h3)) (Submodule.smul_mem _ _ h0))
    · exact h2
    · exact h3
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩

lemma indep_c (a b c d : ℂ) (hab : ¬ (a = 0 ∧ b = 0)) (hc : c ≠ 0) :
    LinearIndependent ℂ ![w a b c d 1, w a b c d 2, w a b c d 3] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e0 := congrFun hg 0
  have e1 := congrFun hg 1
  have e2 := congrFun hg 2
  have e3 := congrFun hg 3
  simp [Fin.sum_univ_three, w] at e0 e1 e2 e3
  have g1 : g 1 = 0 := by tauto
  have g2 : g 2 = 0 := by tauto
  rw [g1] at e2; rw [g2] at e3
  simp at e2 e3
  have g0 : g 0 = 0 := by tauto
  intro i; fin_cases i <;> simp [g0, g1, g2]

lemma indep_d (a b c d : ℂ) (hab : ¬ (a = 0 ∧ b = 0)) (hd : d ≠ 0) :
    LinearIndependent ℂ ![w a b c d 0, w a b c d 2, w a b c d 3] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e0 := congrFun hg 0
  have e1 := congrFun hg 1
  have e2 := congrFun hg 2
  have e3 := congrFun hg 3
  simp [Fin.sum_univ_three, w] at e0 e1 e2 e3
  have g1 : g 1 = 0 := by tauto
  have g2 : g 2 = 0 := by tauto
  rw [g1] at e0; rw [g2] at e1
  simp at e0 e1
  have g0 : g 0 = 0 := by tauto
  intro i; fin_cases i <;> simp [g0, g1, g2]

end OMA.P_mo_374137

open OMA.P_mo_374137 in
theorem OMA.solution : type_of% @OMA.S_mo_374137.main := by
  intro a b c d
  constructor
  · rw [Fintype.not_linearIndependent_iff]
    by_cases h : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      refine ⟨![1, 0, 0, 0], ?_, 0, by simp⟩
      funext k; fin_cases k <;> simp [Fin.sum_univ_four, w]
    · refine ⟨![c, d, -a, -b], ?_, ?_⟩
      · funext k; fin_cases k <;> simp [Fin.sum_univ_four, w] <;> ring
      · by_contra hall
        push_neg at hall
        have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
        simp at h0 h1 h2 h3
        exact h ⟨h2, h3, h0, h1⟩
  · intro hab hcd
    by_cases hc : c ≠ 0
    · rw [span_eq_c a b c d hc, finrank_span_eq_card (indep_c a b c d hab hc)]
      simp
    · have hd : d ≠ 0 := by
        intro hd; exact hcd ⟨not_not.mp hc, hd⟩
      rw [span_eq_d a b c d hd, finrank_span_eq_card (indep_d a b c d hab hd)]
      simp
