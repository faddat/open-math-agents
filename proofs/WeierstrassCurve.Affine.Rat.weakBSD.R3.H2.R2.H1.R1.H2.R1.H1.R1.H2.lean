import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro A _ P hfin
  have h1 := Submodule.rank_quotient_add_rank (Submodule.span ℤ ({P} : Set A))
  have h2 : Module.rank ℤ (A ⧸ Submodule.span ℤ ({P} : Set A)) = 0 := by
    rw [rank_eq_zero_iff]
    intro x
    refine ⟨(Nat.card (A ⧸ Submodule.span ℤ ({P} : Set A)) : ℤ), ?_, ?_⟩
    · exact_mod_cast Nat.card_pos.ne'
    · rw [natCast_zsmul]
      exact card_nsmul_eq_zero'
  have h3 : Module.rank ℤ (Submodule.span ℤ ({P} : Set A)) ≤ 1 :=
    (rank_span_le _).trans (by simp)
  rw [← h1, h2, zero_add]
  exact h3
