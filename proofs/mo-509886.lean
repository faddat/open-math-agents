import OMAStatements.S_mo_509886
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_509886.main := by
  intro C _ _ _ rank hrank hendo J _ hJ F
  haveI : Nonempty J := hJ.nonempty
  haveI : Finite (Set.range F.obj) := Set.finite_coe_iff.2 (Set.toFinite _)
  haveI : Nonempty (Set.range F.obj) := ⟨⟨F.obj (Classical.arbitrary J), _, rfl⟩⟩
  obtain ⟨⟨X0, j0, rfl⟩, hmax⟩ := Finite.exists_max (fun x : Set.range F.obj => rank x.1)
  have hmax' : ∀ j, rank (F.obj j) ≤ rank (F.obj j0) := fun j => hmax ⟨F.obj j, j, rfl⟩
  have heq : ∀ (l : J) (_ : j0 ⟶ l), F.obj l = F.obj j0 := by
    intro l a
    by_contra hne
    have := hrank (F.map a) (Ne.symm hne)
    have := hmax' l
    omega
  have key : ∀ (l l' : J) (hl : F.obj l = F.obj j0) (hl' : F.obj l' = F.obj j0) (m : l ⟶ l'),
      F.map m ≫ eqToHom hl' = eqToHom hl := by
    intro l l' hl hl' m
    have h1 := hendo _ (eqToHom hl.symm ≫ F.map m ≫ eqToHom hl')
    calc F.map m ≫ eqToHom hl' = eqToHom hl ≫ (eqToHom hl.symm ≫ F.map m ≫ eqToHom hl') := by
          simp
      _ = eqToHom hl := by rw [h1, Category.comp_id]
  let Φ : ∀ k : J, StructuredArrow (j0, k) (Functor.diag J) → (F.obj k ⟶ F.obj j0) :=
    fun k A => F.map A.hom.2 ≫ eqToHom (heq A.right A.hom.1)
  have hΦ : ∀ k (A B : StructuredArrow (j0, k) (Functor.diag J)), Φ k A = Φ k B := by
    intro k
    apply constant_of_preserves_morphisms
    intro A B m
    have w := m.w
    have w1 : A.hom.1 ≫ m.right = B.hom.1 := by
      have := congrArg Prod.fst w; simpa using this
    have w2 : A.hom.2 ≫ m.right = B.hom.2 := by
      have := congrArg Prod.snd w; simpa using this
    simp only [Φ]
    rw [← w2, F.map_comp, Category.assoc, key A.right B.right _ _ m.right]
  let A0 : ∀ k : J, StructuredArrow (j0, k) (Functor.diag J) := fun k => Classical.arbitrary _
  let ι : ∀ k : J, F.obj k ⟶ F.obj j0 := fun k => Φ k (A0 k)
  have hι : ∀ k A, ι k = Φ k A := fun k A => hΦ k _ _
  let cocone : Cocone F :=
    { pt := F.obj j0
      ι := { app := ι
             naturality := by
               intro k k' g
               simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
               let B : StructuredArrow (j0, k) (Functor.diag J) :=
                 StructuredArrow.mk (Y := (A0 k').right) ((A0 k').hom.1, g ≫ (A0 k').hom.2)
               rw [hι k B]
               simp only [Φ, B, StructuredArrow.mk_right, StructuredArrow.mk_hom_eq_self,
                 F.map_comp, Category.assoc]
               rfl } }
  refine ⟨⟨⟨cocone, ?_⟩⟩⟩
  have hι0 : ι j0 = 𝟙 _ := by
    rw [hι j0 (StructuredArrow.mk (Y := j0) (𝟙 j0, 𝟙 j0))]
    simp [Φ]
  exact
    { desc := fun s => s.ι.app j0
      fac := by
        intro s k
        show ι k ≫ s.ι.app j0 = s.ι.app k
        rw [hι k (A0 k)]
        simp only [Φ, Category.assoc]
        have hn := s.ι.naturality (A0 k).hom.1
        have hn2 := s.ι.naturality (A0 k).hom.2
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at hn hn2
        rw [← hn, ← hn2]
        congr 1
        rw [← Category.assoc, hendo _ (eqToHom _ ≫ F.map _)]
        exact Category.id_comp _
      uniq := by
        intro s m hm
        have := hm j0
        show m = s.ι.app j0
        rw [← this]
        show m = ι j0 ≫ m
        rw [hι0, Category.id_comp] }
