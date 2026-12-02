import OMAStatements.S_mo_444294
import Mathlib

open OMA.S_mo_444294 

theorem OMA.solution : type_of% @OMA.S_mo_444294.main := by
  intro G _
  have hsub : ∀ x y : NPair G, rel x y → x.H ≤ y.H ∨ True := fun _ _ _ => Or.inr trivial
  refine { refl := ?_, trans := ?_, antisymm := ?_ }
  · intro x
    exact ⟨le_rfl, fun h hh => ⟨1, one_mem _, h, hh, by simp⟩⟩
  · intro x y z hxy hyz
    refine ⟨hyz.1.trans hxy.1, fun h hh => ?_⟩
    obtain ⟨n, hn, h', hh', rfl⟩ := hxy.2 h hh
    obtain ⟨n', hn', h'', hh'', rfl⟩ := hyz.2 h' hh'
    exact ⟨n * n', mul_mem hn (hxy.1 hn'), h'', hh'', by group⟩
  · intro x y hxy hyx
    have hN : x.N = y.N := le_antisymm hyx.1 hxy.1
    have hH : ∀ a b : NPair G, rel a b → a.N = b.N → a.H ≤ b.H := by
      intro a b hab hNab h hh
      obtain ⟨n, hn, h', hh', rfl⟩ := hab.2 h hh
      rw [hNab] at hn
      exact mul_mem (b.le hn) hh'
    have hHe : x.H = y.H := le_antisymm (hH x y hxy hN) (hH y x hyx hN.symm)
    cases x; cases y
    simp only at hN hHe
    subst hN; subst hHe
    rfl
