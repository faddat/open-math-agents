import OMAReductions.R_mo_52552_R1
import Mathlib

/-! Solvable finite groups with trivial integral first homology are trivial:
`H₁(G; ℤ) ≅ Gᵃᵇ ⊗ ℤ ≅ Gᵃᵇ`, so `G` is perfect, and a perfect solvable group is trivial. -/

open scoped TensorProduct

namespace OMA.mo52552H1

theorem perfect_of_H1 (G : Type) [Group G]
    (h : Subsingleton (groupHomology (Rep.trivial ℤ G ℤ) 1)) : commutator G = ⊤ := by
  have e := groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)
  have h2 : Subsingleton ((Additive (Abelianization G)) ⊗[ℤ] ℤ) :=
    e.symm.injective.subsingleton
  have h3 : Subsingleton (Additive (Abelianization G)) :=
    (TensorProduct.rid ℤ (Additive (Abelianization G))).symm.injective.subsingleton
  rw [eq_top_iff]
  intro g _
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  have := h3.elim (Additive.ofMul (Abelianization.of g)) (Additive.ofMul 1)
  simpa using this

theorem trivial_of (G : Type) [Group G] (hs : Group.IsSolvable G)
    (h : Subsingleton (groupHomology (Rep.trivial ℤ G ℤ) 1)) : Subsingleton G := by
  have hc := perfect_of_H1 G h
  have hd : ∀ n, derivedSeries G n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [derivedSeries_succ, ih, ← commutator_def, hc]
  obtain ⟨n, hn⟩ := hs.solvable
  rw [hd n] at hn
  constructor
  intro a b
  have ha : a ∈ (⊥ : Subgroup G) := hn ▸ Subgroup.mem_top a
  have hb : b ∈ (⊥ : Subgroup G) := hn ▸ Subgroup.mem_top b
  rw [Subgroup.mem_bot] at ha hb
  rw [ha, hb]

end OMA.mo52552H1

theorem OMA.solution : OMA.R_mo_52552_R1.H1 := by
  intro G _ _ hs h
  exact OMA.mo52552H1.trivial_of G hs h
