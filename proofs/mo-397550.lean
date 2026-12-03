import OMAStatements.S_mo_397550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397550.main := by
  intro X Y _ _ f
  constructor
  · intro h x1 x2 hx
    have hP : OMA.S_mo_397550.LiftsAgainstTerminal f PUnit := by
      intro g y hg
      exact ⟨g PUnit.unit, hg _, fun a => rfl⟩
    obtain ⟨x, -, hx'⟩ := h PUnit PUnit hP hP
      ⟨Sum.elim (fun _ => x1) (fun _ => x2),
        continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩⟩ (f x1)
      (by rintro (a | a) <;> simp [hx])
    have e1 := hx' (Sum.inl PUnit.unit)
    have e2 := hx' (Sum.inr PUnit.unit)
    simp only [ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr] at e1 e2
    rw [e1, e2]
  · intro hf A B _ _ hA hB g y hg
    by_cases hne : Nonempty (A ⊕ B)
    · obtain ⟨a0⟩ := hne
      exact ⟨g a0, hg a0, fun a => hf ((hg a).trans (hg a0).symm)⟩
    · have hAe : IsEmpty A := ⟨fun a => hne ⟨Sum.inl a⟩⟩
      obtain ⟨x, hx, -⟩ := hA ⟨fun a => isEmptyElim a, continuous_of_const fun a _ => isEmptyElim a⟩
        y (fun a => isEmptyElim a)
      exact ⟨x, hx, fun a => (hne ⟨a⟩).elim⟩
