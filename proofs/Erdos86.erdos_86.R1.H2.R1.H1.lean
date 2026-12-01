import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1
import Mathlib

/-!
# Erdos86.erdos_86.R1.H2.R1.H1: enumerate the endpoints of a matching

List M along M.equivFin; u and v take the first and second endpoints. Two listed edges sharing an
endpoint are the same edge, and an edge has distinct endpoints, so all 2 |M| endpoints differ.
-/

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1.H1 := by
  intro V M hne hdis
  let g : Fin M.card ≃ M := M.equivFin.symm
  have key : ∀ j k : Fin M.card, ∀ x : V, x ∈ ({(g j).1.1, (g j).1.2} : Set V) →
      x ∈ ({(g k).1.1, (g k).1.2} : Set V) → j = k := by
    intro j k x hj hk
    by_contra hjk
    have hgne : (g j).1 ≠ (g k).1 := by
      intro e
      exact hjk (g.injective (Subtype.ext e))
    exact Set.disjoint_left.mp (hdis _ (g j).2 _ (g k).2 hgne) hj hk
  refine ⟨fun j => (g j).1.1, fun j => (g j).1.2, ?_, fun j => (g j).2⟩
  rintro ⟨b1, j⟩ ⟨b2, k⟩ h
  cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, if_false, if_true] at h
  · have := key j k (g j).1.2 (by simp) (by simp [h])
    rw [this]
  · have hjk := key j k (g j).1.2 (by simp) (by simp [h])
    subst hjk
    exact absurd h.symm (hne _ (g j).2)
  · have hjk := key j k (g j).1.1 (by simp) (by simp [h])
    subst hjk
    exact absurd h (hne _ (g j).2)
  · have := key j k (g j).1.1 (by simp) (by simp [h])
    rw [this]
