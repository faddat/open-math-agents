import OMAStatements.S_mo_201773
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201773.main := by
  intro X _ _ x
  constructor
  · intro hC
    obtain ⟨Z, hZ, hCZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hC
    have hxZ : x ∈ Z := hCZ mem_connectedComponent
    refine ⟨Z, hZ, hxZ, fun W hW hWZ => ?_⟩
    by_contra hnd
    rw [Set.not_disjoint_iff] at hnd
    obtain ⟨y, hyW, hyZ⟩ := hnd
    have hU : IsPreconnected (W ∪ Z) :=
      IsPreconnected.union y hyW hyZ hW.1.2.isPreconnected hZ.1.2.isPreconnected
    have h1 : W ∪ Z ⊆ connectedComponent x := hU.subset_connectedComponent (Or.inr hxZ)
    have h2 : W ≤ Z := fun w hw => hCZ (h1 (Or.inl hw))
    exact hWZ (le_antisymm h2 (hW.2 hZ.1 h2))
  · rintro ⟨Z, hZ, hxZ, hdisj⟩
    have hZc : IsClosed Z := isClosed_of_mem_irreducibleComponents _ hZ
    have hcompl : Zᶜ = ⋃ W ∈ irreducibleComponents X \ {Z}, W := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff,
        exists_prop]
      constructor
      · intro hy
        have : y ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
        obtain ⟨W, hW, hyW⟩ := this
        exact ⟨W, ⟨hW, fun h => hy (h ▸ hyW)⟩, hyW⟩
      · rintro ⟨W, ⟨hW, hWZ⟩, hyW⟩ hyZ
        exact Set.disjoint_left.mp (hdisj W hW hWZ) hyW hyZ
    have hZo : IsOpen Z := by
      rw [← isClosed_compl_iff, hcompl]
      exact (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.sdiff).isClosed_biUnion
        (fun W hW => isClosed_of_mem_irreducibleComponents _ hW.1)
    have h1 : connectedComponent x ⊆ Z := IsClopen.connectedComponent_subset ⟨hZc, hZo⟩ hxZ
    have h2 : Z ⊆ connectedComponent x := hZ.1.2.isPreconnected.subset_connectedComponent hxZ
    rw [Set.Subset.antisymm h1 h2]
    exact hZ.1
