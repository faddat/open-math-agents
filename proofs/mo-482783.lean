import OMAStatements.S_mo_482783
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_482783.main := by
  intro X
  constructor
  · rintro ⟨f, h1, h2⟩
    refine ⟨⟨f ∅⟩, ⟨fun x y => ?_⟩⟩
    by_contra hxy
    have pair : ∀ a b : X, a ≠ b → f {a, b} = f ∅ := by
      intro a b hab
      have := h2 {{a}, {b}}
      rw [Set.sInter_pair, Set.image_pair, h1, h1,
        Set.singleton_inter_eq_empty.mpr (by simpa using hab)] at this
      exact this.symm
    have key : ∀ a b : X, a ≠ b → a = f ∅ := by
      intro a b hab
      have := h2 {{a, b}, {a}}
      rw [Set.sInter_pair, Set.image_pair, pair a b hab, h1,
        show ({a, b} : Set X) ∩ {a} = {a} by ext z; simp, h1] at this
      by_contra hc
      rw [pair (f ∅) a (Ne.symm hc)] at this
      exact hc this
    exact hxy ((key x y hxy).trans (key y x (Ne.symm hxy)).symm)
  · rintro ⟨⟨x0⟩, hs⟩
    exact ⟨fun _ => x0, fun x => Subsingleton.elim _ _, fun U => rfl⟩
