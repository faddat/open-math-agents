import OMAStatements.S_mo_312107
import Mathlib

namespace OMA.P312107

open OMA.S_mo_312107

theorem solution : type_of% @OMA.S_mo_312107.main := by
  intro n _ parts _
  set W := withinBlockSpan parts with hW
  have hgen : ∀ color i j, (parts color).r i j → lineDifference color i j ∈ W := by
    intro color i j h
    exact Submodule.subset_span ⟨color, i, j, h, rfl⟩
  constructor
  · rintro ⟨p, hp⟩ color i j hr hmem
    have hvan : ∀ f ∈ W, f p = 0 := by
      intro f hf
      refine Submodule.span_induction (p := fun f _ => f p = 0) ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨c, a, b, hab, rfl⟩
        simp [lineDifference, ((hp c a b).1 hab)]
      · simp
      · intro x y _ _ hx hy
        simp [hx, hy]
      · intro r x _ hx
        simp [hx]
    have := hvan _ hmem
    apply hr
    rw [hp]
    simpa [lineDifference, sub_eq_zero] using this
  · intro h
    let ι := {k : Fin 3 × Fin n × Fin n // ¬ (parts k.1).r k.2.1 k.2.2}
    let U : Submodule ℝ (Placement n) := W.dualCoannihilator
    have hex : ∀ k : ι, ∃ x ∈ U, lineDifference k.1.1 k.1.2.1 k.1.2.2 x ≠ 0 := by
      intro k
      have hk := h k.1.1 k.1.2.1 k.1.2.2 k.2
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)] at hk
      rw [Submodule.mem_dualAnnihilator] at hk
      push Not at hk
      exact hk
    obtain ⟨p, hpU, hp⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists U
      (fun k : ι => lineDifference k.1.1 k.1.2.1 k.1.2.2) hex
    refine ⟨p, fun color i j => ⟨fun hr => ?_, fun he => ?_⟩⟩
    · have := (Submodule.mem_dualCoannihilator p).1 hpU _ (hgen color i j hr)
      simpa [lineDifference, sub_eq_zero] using this
    · by_contra hr
      apply hp ⟨(color, i, j), hr⟩
      simp [lineDifference, he]

end OMA.P312107

theorem OMA.solution : type_of% @OMA.S_mo_312107.main := OMA.P312107.solution
