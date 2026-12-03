import OMAStatements.S_mo_408227
import Mathlib

namespace X408227

theorem ideal_closure {R : Type} [Ring R] (B : Set R) (hB : ∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B) :
    ∀ r x : R, x ∈ AddSubgroup.closure B →
      r * x ∈ AddSubgroup.closure B ∧ x * r ∈ AddSubgroup.closure B := by
  intro r x hx
  induction hx using AddSubgroup.closure_induction with
  | mem y hy => exact ⟨AddSubgroup.subset_closure (hB r y hy).1, AddSubgroup.subset_closure (hB r y hy).2⟩
  | zero => simp
  | add y z _ _ h1 h2 =>
    rw [mul_add, add_mul]; exact ⟨add_mem h1.1 h2.1, add_mem h1.2 h2.2⟩
  | neg y _ h1 =>
    rw [mul_neg, neg_mul]; exact ⟨neg_mem h1.1, neg_mem h1.2⟩

end X408227

theorem OMA.solution : type_of% @OMA.S_mo_408227.main := by
  refine ⟨fun R _ B => ⟨⟨fun hB => ⟨B, ?_⟩, ?_⟩, X408227.ideal_closure B⟩, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, OMA.S_mo_408227.multiples, Set.mem_setOf_eq]
    constructor
    · intro hx; exact ⟨x, hx, 1, 1, by simp⟩
    · rintro ⟨b, hb, r, s, rfl⟩; exact (hB _ _ (hB r b hb).1).2
  · rintro ⟨C, rfl⟩ r x hx
    simp only [Set.mem_iUnion, OMA.S_mo_408227.multiples, Set.mem_setOf_eq] at hx ⊢
    obtain ⟨b, hb, r', s, rfl⟩ := hx
    exact ⟨⟨b, hb, r * r', s, by noncomm_ring⟩, ⟨b, hb, r', s * r, by noncomm_ring⟩⟩
  · intro K R _ _ _ B hB
    apply Set.Subset.antisymm
    · let S : Submodule K R :=
        { toAddSubmonoid := (AddSubgroup.closure B).toAddSubmonoid
          smul_mem' := fun c x hx => by
            rw [Algebra.smul_def]
            exact (X408227.ideal_closure B hB _ x hx).1 }
      have : Submodule.span K B ≤ S := Submodule.span_le.mpr (fun x hx => AddSubgroup.subset_closure hx)
      exact this
    · intro x hx
      have : AddSubgroup.closure B ≤ (Submodule.span K B).toAddSubgroup :=
        (AddSubgroup.closure_le _).mpr Submodule.subset_span
      exact this hx
  · refine ⟨{x | x.1 = 0 ∨ x.2 = 0}, ?_, ?_, ?_⟩
    · rintro r b (hb | hb)
      · exact ⟨Or.inl (by simp [hb]), Or.inl (by simp [hb])⟩
      · exact ⟨Or.inr (by simp [hb]), Or.inr (by simp [hb])⟩
    · rw [eq_top_iff]
      rintro ⟨a, c⟩ -
      have h1 : ((1 : ℚ), (0 : ℚ)) ∈ Submodule.span ℚ {x : ℚ × ℚ | x.1 = 0 ∨ x.2 = 0} :=
        Submodule.subset_span (Or.inr rfl)
      have h2 : ((0 : ℚ), (1 : ℚ)) ∈ Submodule.span ℚ {x : ℚ × ℚ | x.1 = 0 ∨ x.2 = 0} :=
        Submodule.subset_span (Or.inl rfl)
      have := add_mem (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ c h2)
      simpa using this
    · intro h
      have : ((1 : ℚ), (1 : ℚ)) ∈ {x : ℚ × ℚ | x.1 = 0 ∨ x.2 = 0} := by rw [h]; trivial
      simp at this
