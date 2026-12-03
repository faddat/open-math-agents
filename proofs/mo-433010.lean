import OMAStatements.S_mo_433010
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_433010.main := by
  intro A _ chars
  have hchar : chars = ⋂ a : A, ⋂ b : A,
      (fun f : A → ZMod 2 => (f (a + b), f (a * b), f a, f b)) ⁻¹'
        {t | t.1 = t.2.2.1 + t.2.2.2 ∧ t.2.1 = t.2.2.1 * t.2.2.2} := by
    ext f
    simp only [chars, Set.mem_range, Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · rintro ⟨g, rfl⟩ a b
      exact ⟨map_add g a b, map_mul g a b⟩
    · intro h
      have h0 : f 0 = 0 := by
        have := (h 0 0).1
        rw [add_zero] at this
        have h2 : f 0 + f 0 = 0 := CharTwo.add_self_eq_zero (f 0)
        rw [← this] at h2
        exact h2
      let g : A →ₙ+* ZMod 2 :=
        { toFun := f
          map_zero' := h0
          map_add' := fun a b => (h a b).1
          map_mul' := fun a b => (h a b).2 }
      exact ⟨g, rfl⟩
  have hclosed : IsClosed chars := by
    rw [hchar]
    refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    exact IsClosed.preimage (by fun_prop) (isClosed_discrete _)
  refine ⟨hclosed, hclosed.isCompact, ?_⟩
  intro f g hfg
  ext a
  have h := congrArg (fun s : Set A => a ∈ s) hfg
  simp only [Set.mem_setOf_eq, eq_iff_iff] at h
  have hf : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hf (f a) with h1 | h1 <;> rcases hf (g a) with h2 | h2
  · rw [h1, h2]
  · exact absurd (h.mp h1) (by rw [h2]; decide)
  · exact absurd (h.mpr h2) (by rw [h1]; decide)
  · rw [h1, h2]
