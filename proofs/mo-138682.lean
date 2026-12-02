import OMAStatements.S_mo_138682
import Mathlib

namespace OMA.M138682

open OMA.S_mo_138682

variable {I : Type} [Preorder I] {X : I → Type} [∀ i, CompleteLattice (X i)]
  (f : ∀ i j, i ≤ j → sSupHom (X i) (X j))

lemma hull_compat (A : Set (Sigma X)) : Compatible f (hull f A) := by
  constructor
  · intro i u
    simp only [hull, Set.mem_sInter, Set.mem_setOf_eq]
    constructor
    · intro h x hx S hS
      exact (hS.2.1 i u).mp (h S hS) x hx
    · intro h S hS
      exact (hS.2.1 i u).mpr (fun x hx => h x hx S hS)
  · intro i j h x
    simp only [hull, Set.mem_sInter, Set.mem_setOf_eq]
    constructor
    · intro hh S hS
      exact (hS.2.2 i j h x).mp (hh S hS)
    · intro hh S hS
      exact (hS.2.2 i j h x).mpr (hh S hS)

lemma subset_hull (A : Set (Sigma X)) : A ⊆ hull f A := fun _ ha _ hS => hS.1 ha

lemma hull_min {A S : Set (Sigma X)} (hAS : A ⊆ S) (hS : Compatible f S) : hull f A ⊆ S :=
  fun _ ha => ha S ⟨hAS, hS⟩

end OMA.M138682

open OMA.S_mo_138682 OMA.M138682 in
theorem OMA.solution : type_of% @OMA.S_mo_138682.main := by
  intro I _ X _ f
  let J : Set (ClosedSets f) → ClosedSets f :=
    fun S => ⟨hull f (⋃₀ (Subtype.val '' S)), hull_compat f _⟩
  let e : ∀ i, X i → ClosedSets f := fun i x => ⟨hull f {⟨i, x⟩}, hull_compat f _⟩
  refine ⟨J, e, fun S => rfl, ?_, fun i x => rfl, ?_, ?_, ?_⟩
  · intro A S
    constructor
    · intro h T hT a ha
      exact h (subset_hull f _ (Set.mem_sUnion.mpr ⟨T.val, ⟨T, hT, rfl⟩, ha⟩))
    · intro h
      exact hull_min f (Set.sUnion_subset (by rintro _ ⟨T, hT, rfl⟩; exact h T hT)) S.2
  · intro i u
    apply Subtype.ext
    show hull f {⟨i, sSup u⟩} = hull f (⋃₀ (Subtype.val '' (e i '' u)))
    apply subset_antisymm
    · apply hull_min f _ (hull_compat f _)
      rw [Set.singleton_subset_iff]
      refine ((hull_compat f (⋃₀ (Subtype.val '' (e i '' u)))).1 i u).mpr (fun x hx => ?_)
      exact subset_hull f _ (Set.mem_sUnion.mpr ⟨hull f {⟨i, x⟩}, ⟨e i x, ⟨x, hx, rfl⟩, rfl⟩,
        subset_hull f _ (Set.mem_singleton _)⟩)
    · apply hull_min f _ (hull_compat f _)
      apply Set.sUnion_subset
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      apply hull_min f _ (hull_compat f _)
      rw [Set.singleton_subset_iff]
      exact ((hull_compat f {⟨i, sSup u⟩}).1 i u).mp (subset_hull f _ (Set.mem_singleton _)) x hx
  · intro i j h x
    apply Subtype.ext
    show hull f {⟨j, f i j h x⟩} = hull f {⟨i, x⟩}
    unfold hull
    congr 1
    ext S
    simp only [Set.mem_setOf_eq, Set.singleton_subset_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(h2.2 i j h x).mp h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(h2.2 i j h x).mpr h1, h2⟩
  · intro Y _ g hg
    let G : ClosedSets f → Y := fun T => ⨆ a ∈ T.val, g a.1 a.2
    have hullsup : ∀ A : Set (Sigma X),
        (⨆ a ∈ hull f A, g a.1 a.2) = ⨆ a ∈ A, g a.1 a.2 := by
      intro A
      apply le_antisymm
      · set M := ⨆ a ∈ A, g a.1 a.2 with hM
        have hcomp : Compatible f {a : Sigma X | g a.1 a.2 ≤ M} := by
          constructor
          · intro i u
            show g i (sSup u) ≤ M ↔ ∀ x ∈ u, g i x ≤ M
            rw [map_sSup, sSup_image]
            exact iSup₂_le_iff
          · intro i j h x
            show g j (f i j h x) ≤ M ↔ g i x ≤ M
            rw [hg]
        have hAS : A ⊆ {a : Sigma X | g a.1 a.2 ≤ M} :=
          fun a ha => le_iSup₂ (f := fun (a : Sigma X) (_ : a ∈ A) => g a.1 a.2) a ha
        exact iSup₂_le fun a ha => hull_min f hAS hcomp ha
      · exact iSup₂_le fun a ha =>
          le_iSup₂ (f := fun (a : Sigma X) (_ : a ∈ hull f A) => g a.1 a.2) a (subset_hull f A ha)
    have hGJ : ∀ S, G (J S) = sSup (G '' S) := by
      intro S
      show (⨆ a ∈ hull f (⋃₀ (Subtype.val '' S)), g a.1 a.2) = sSup (G '' S)
      rw [hullsup, sSup_image]
      apply le_antisymm
      · refine iSup₂_le fun a ha => ?_
        obtain ⟨_, ⟨T, hT, rfl⟩, haT⟩ := ha
        exact le_trans (le_iSup₂ (f := fun (a : Sigma X) (_ : a ∈ T.val) => g a.1 a.2) a haT)
          (le_iSup₂ (f := fun (T : ClosedSets f) (_ : T ∈ S) => G T) T hT)
      · exact iSup₂_le fun T hT => iSup₂_le fun a ha =>
          le_iSup₂ (f := fun (a : Sigma X) (_ : a ∈ ⋃₀ (Subtype.val '' S)) => g a.1 a.2) a
            (Set.mem_sUnion.mpr ⟨T.val, ⟨T, hT, rfl⟩, ha⟩)
    have hGe : ∀ i x, G (e i x) = g i x := by
      intro i x
      show (⨆ a ∈ hull f {⟨i, x⟩}, g a.1 a.2) = g i x
      rw [hullsup, iSup_singleton]
    refine ⟨G, ⟨hGJ, hGe⟩, ?_⟩
    rintro G' ⟨hJ, he⟩
    funext T
    let A : Set (ClosedSets f) := {E | ∃ a ∈ T.val, E = e a.1 a.2}
    have hTJ : J A = T := by
      apply Subtype.ext
      show hull f (⋃₀ (Subtype.val '' A)) = T.val
      apply subset_antisymm
      · apply hull_min f _ T.2
        apply Set.sUnion_subset
        rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact hull_min f (Set.singleton_subset_iff.mpr ha) T.2
      · intro a ha
        exact subset_hull f _ (Set.mem_sUnion.mpr ⟨(e a.1 a.2).val, ⟨e a.1 a.2, ⟨a, ha, rfl⟩, rfl⟩,
          subset_hull f _ (Set.mem_singleton _)⟩)
    calc G' T = G' (J A) := by rw [hTJ]
      _ = sSup (G' '' A) := hJ A
      _ = sSup (G '' A) := by
        congr 1
        apply Set.image_congr
        rintro _ ⟨a, _, rfl⟩
        rw [he, hGe]
      _ = G (J A) := (hGJ A).symm
      _ = G T := by rw [hTJ]
