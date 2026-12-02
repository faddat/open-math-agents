import OMAStatements.S_mo_34741
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_34741.main := by
  intro h
  let α := {p : Bool × Bool // p ≠ (false, false)}
  let x : α := ⟨(true, false), by decide⟩
  let y : α := ⟨(false, true), by decide⟩
  let t : α := ⟨(true, true), by decide⟩
  have hab : LowerSet.Iic x ⊓ LowerSet.Iic y = ⊥ := by
    ext z
    obtain ⟨⟨c, d⟩, hz⟩ := z
    simp only [LowerSet.coe_inf, LowerSet.coe_bot, Set.mem_inter_iff, LowerSet.coe_Iic,
      Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    have e1 : (c, d) ≤ (true, false) := h1
    have e2 : (c, d) ≤ (false, true) := h2
    apply hz
    revert e1 e2
    cases c <;> cases d <;> decide
  have hxt : x ≤ t := by
    show (true, false) ≤ (true, true)
    decide
  have hyt : y ≤ t := by
    show (false, true) ≤ (true, true)
    decide
  have h1 := h (LowerSet α) (LowerSet.Iic x) (LowerSet.Iic y)
  rw [hab, compl_bot, top_himp] at h1
  have ht : t ∈ ((LowerSet.Iic x)ᶜ ⊔ (LowerSet.Iic y)ᶜ : LowerSet α) := by
    rw [h1]
    trivial
  rcases (LowerSet.mem_sup_iff.mp ht) with h2 | h2
  · have hx : x ∈ (LowerSet.Iic x)ᶜ := (LowerSet.Iic x)ᶜ.lower hxt h2
    have hm : x ∈ LowerSet.Iic x ⊓ (LowerSet.Iic x)ᶜ := ⟨LowerSet.mem_Iic_iff.mpr le_rfl, hx⟩
    rw [inf_compl_self] at hm
    exact hm
  · have hy : y ∈ (LowerSet.Iic y)ᶜ := (LowerSet.Iic y)ᶜ.lower hyt h2
    have hm : y ∈ LowerSet.Iic y ⊓ (LowerSet.Iic y)ᶜ := ⟨LowerSet.mem_Iic_iff.mpr le_rfl, hy⟩
    rw [inf_compl_self] at hm
    exact hm
