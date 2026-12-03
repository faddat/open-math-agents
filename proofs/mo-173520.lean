import OMAStatements.S_mo_173520
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_173520.main := by
  intro a b hc ha hb
  have H := (frobeniusNumber_iff.1 (frobeniusNumber_pair hc ha hb))
  simp only [AddSubmonoid.mem_closure_pair, smul_eq_mul] at H
  obtain ⟨h1, h2⟩ := H
  refine ⟨fun ⟨i, j, h⟩ => h1 ⟨i, j, h.symm⟩, fun k hk => ?_⟩
  obtain ⟨i, j, h⟩ := h2 k hk
  exact ⟨i, j, h.symm⟩
