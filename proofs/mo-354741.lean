import OMAStatements.S_mo_354741
import Mathlib

namespace OMA354741

open CategoryTheory

theorem dl_ext {E B : Type 1} [LargeCategory.{0} E] [LargeCategory.{0} B] {P : E ⥤ B} {e : E}
    {b : B} {f : b ⟶ P.obj e} (l l' : OMA.S_mo_354741.DiscreteLift P e b f)
    (h1 : l.src = l'.src) (h2 : HEq l.hom l'.hom) : l = l' := by
  cases l; cases l'; cases h1; cases h2; rfl

section Part1

variable {C T : Type 1} [LargeCategory.{0} C] [LargeCategory.{0} T] (F : C ⥤ T)

structure DObj where
  t : T
  α : ConnectedComponents (StructuredArrow t F)

variable {F}

def pull {t t' : T} (h : t ⟶ t') (α : ConnectedComponents (StructuredArrow t' F)) :
    ConnectedComponents (StructuredArrow t F) :=
  (StructuredArrow.map h).mapConnectedComponents α

theorem pull_mk {t t' : T} (h : t ⟶ t') (y : StructuredArrow t' F) :
    pull h (Quotient.mk _ y) = Quotient.mk _ (StructuredArrow.mk (h ≫ y.hom)) := rfl

theorem pull_id (t : T) (α : ConnectedComponents (StructuredArrow t F)) : pull (𝟙 t) α = α := by
  induction α using Quotient.inductionOn with
  | h y =>
    rw [pull_mk]
    apply Quotient.sound
    exact Zigzag.of_hom (StructuredArrow.homMk (𝟙 _) (by simp))

theorem pull_comp {t t' t'' : T} (h : t ⟶ t') (h' : t' ⟶ t'')
    (α : ConnectedComponents (StructuredArrow t'' F)) : pull (h ≫ h') α = pull h (pull h' α) := by
  induction α using Quotient.inductionOn with
  | h y =>
    rw [pull_mk, pull_mk, pull_mk]
    apply Quotient.sound
    exact Zigzag.of_hom (StructuredArrow.homMk (𝟙 _) (by simp))

instance DCat : LargeCategory.{0} (DObj F) where
  Hom X Y := {h : X.t ⟶ Y.t // pull h Y.α = X.α}
  id X := ⟨𝟙 _, pull_id _ _⟩
  comp f g := ⟨f.1 ≫ g.1, by rw [pull_comp, g.2, f.2]⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)

@[simp] theorem D_comp_val {X Y Z : DObj F} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl

@[simp] theorem D_id_val (X : DObj F) : (𝟙 X : X ⟶ X).1 = 𝟙 X.t := rfl

variable (F)

def Pf : DObj F ⥤ T where
  obj X := X.t
  map f := f.1

theorem J_map_pf {c c' : C} (g : c ⟶ c') :
    pull (F.map g) (Quotient.mk _ (StructuredArrow.mk (𝟙 (F.obj c')))) =
      (Quotient.mk _ (StructuredArrow.mk (𝟙 (F.obj c))) : ConnectedComponents (StructuredArrow (F.obj c) F)) := by
  rw [pull_mk]
  apply Quotient.sound
  exact Zigzag.of_inv (StructuredArrow.homMk g (by simp))

def Jf : C ⥤ DObj F where
  obj c := ⟨F.obj c, Quotient.mk _ (StructuredArrow.mk (𝟙 (F.obj c)))⟩
  map g := ⟨F.map g, J_map_pf F g⟩
  map_id c := Subtype.ext (F.map_id c)
  map_comp f g := Subtype.ext (F.map_comp f g)

theorem JP : Jf F ⋙ Pf F = F := rfl

theorem hom_heq {s : T} {β β' : ConnectedComponents (StructuredArrow s F)} {Y : DObj F}
    (hβ : β = β') (g : (⟨s, β⟩ : DObj F) ⟶ Y) (g' : (⟨s, β'⟩ : DObj F) ⟶ Y) (hv : g.1 = g'.1) :
    HEq g g' := by
  subst hβ
  exact heq_of_eq (Subtype.ext hv)

theorem Pf_fib : OMA.S_mo_354741.IsDiscreteFibration (Pf F) := by
  intro e b f
  refine ⟨⟨⟨b, pull f e.α⟩, rfl, ⟨f, rfl⟩, ?_⟩, ?_⟩
  · show f = 𝟙 _ ≫ f
    exact (Category.id_comp f).symm
  rintro ⟨⟨s, β⟩, hobj, ⟨h, hh⟩, hmap⟩
  change s = b at hobj
  subst hobj
  change h = 𝟙 s ≫ f at hmap
  rw [Category.id_comp] at hmap
  subst hmap
  have hh' : (pull (F := F) h e.α : ConnectedComponents (StructuredArrow s F)) = β := hh
  apply dl_ext
  · show (⟨s, β⟩ : DObj F) = ⟨s, pull h e.α⟩
    rw [hh']
  · exact hom_heq F hh'.symm _ _ rfl

theorem mk_comp_id {t : T} {c : C} (h : t ⟶ F.obj c) :
    StructuredArrow.mk (h ≫ (StructuredArrow.mk (𝟙 (F.obj c))).hom) = StructuredArrow.mk h := by
  simp

theorem cls_of_pull {t : T} {c : C} (h : t ⟶ F.obj c) (α : ConnectedComponents (StructuredArrow t F))
    (hp : pull h (Quotient.mk _ (StructuredArrow.mk (𝟙 (F.obj c)))) = α) :
    (Quotient.mk _ (StructuredArrow.mk h) : ConnectedComponents (StructuredArrow t F)) = α := by
  rw [pull_mk, mk_comp_id] at hp
  exact hp

theorem pull_of_cls {t : T} {c : C} (h : t ⟶ F.obj c) (α : ConnectedComponents (StructuredArrow t F))
    (hp : (Quotient.mk _ (StructuredArrow.mk h) : ConnectedComponents (StructuredArrow t F)) = α) :
    pull h (Quotient.mk _ (StructuredArrow.mk (𝟙 (F.obj c)))) = α := by
  rw [pull_mk, mk_comp_id]
  exact hp

theorem Psi_cls (d : DObj F) (Y : StructuredArrow d (Jf F)) :
    (Quotient.mk _ (StructuredArrow.mk Y.hom.1) : ConnectedComponents (StructuredArrow d.t F)) = d.α :=
  cls_of_pull F Y.hom.1 d.α Y.hom.2

def Phi (d : DObj F) (y : StructuredArrow d.t F)
    (hy : (Quotient.mk _ y : ConnectedComponents (StructuredArrow d.t F)) = d.α) :
    StructuredArrow d (Jf F) :=
  StructuredArrow.mk (Y := y.right)
    (⟨y.hom, pull_of_cls F y.hom d.α hy⟩ : d ⟶ (Jf F).obj y.right)

def Phi_map (d : DObj F) {y y' : StructuredArrow d.t F} (hy hy') (g : y ⟶ y') :
    Phi F d y hy ⟶ Phi F d y' hy' :=
  StructuredArrow.homMk g.right (Subtype.ext (StructuredArrow.w g))

theorem zz_lift (d : DObj F) (y0 : StructuredArrow d.t F)
    (hy0 : (Quotient.mk _ y0 : ConnectedComponents (StructuredArrow d.t F)) = d.α) :
    ∀ y, Zigzag y0 y → ∀ hy, Zigzag (Phi F d y0 hy0) (Phi F d y hy) := by
  intro y hz
  induction hz with
  | refl => intro hy; exact Relation.ReflTransGen.refl
  | tail hab hbc ih =>
    rename_i b c
    intro hc
    have hb : (Quotient.mk _ b : ConnectedComponents (StructuredArrow d.t F)) = d.α := by
      rw [← hy0]; exact (Quotient.sound hab).symm
    refine Relation.ReflTransGen.tail (ih hb) ?_
    rcases hbc with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
    · exact Or.inl ⟨Phi_map F d hb hc g⟩
    · exact Or.inr ⟨Phi_map F d hc hb g⟩

instance J_final : (Jf F).Final := ⟨fun d => by
  have hne : Nonempty (StructuredArrow d (Jf F)) := by
    obtain ⟨y, hy⟩ := Quotient.exists_rep d.α
    exact ⟨Phi F d y hy⟩
  apply zigzag_isConnected
  intro Y1 Y2
  have h1 := Psi_cls F d Y1
  have h2 := Psi_cls F d Y2
  have hz : Zigzag (StructuredArrow.mk Y1.hom.1) (StructuredArrow.mk Y2.hom.1) :=
    Quotient.exact (h1.trans h2.symm)
  exact zz_lift F d _ h1 _ hz h2⟩

theorem part1 : ∃ (D : Type 1) (_ : LargeCategory.{0} D) (J : C ⥤ D) (P : D ⥤ T),
    J.Final ∧ OMA.S_mo_354741.IsDiscreteFibration P ∧ J ⋙ P = F :=
  ⟨DObj F, DCat, Jf F, Pf F, J_final F, Pf_fib F, JP F⟩

end Part1

section Part2

open OMA.S_mo_354741

variable {A B E D : Type 1} [LargeCategory.{0} A] [LargeCategory.{0} B] [LargeCategory.{0} E]
  [LargeCategory.{0} D] {L : A ⥤ B} {R : E ⥤ D} {H : A ⥤ E} {G : B ⥤ D}

noncomputable def lft (hR : IsDiscreteFibration R) (e : E) (b : D) (f : b ⟶ R.obj e) :
    DiscreteLift R e b f := Classical.choose (hR e b f)

theorem lft_uniq (hR : IsDiscreteFibration R) {e : E} {b : D} {f : b ⟶ R.obj e}
    (l : DiscreteLift R e b f) : l = lft hR e b f := Classical.choose_spec (hR e b f) l

theorem dl_hom {e : E} {b : D} {f : b ⟶ R.obj e} {l l' : DiscreteLift R e b f} (h : l = l') :
    l.hom = eqToHom (congrArg DiscreteLift.src h) ≫ l'.hom := by
  subst h; simp

theorem hsq (sq : L ⋙ G = H ⋙ R) (a : A) : G.obj (L.obj a) = R.obj (H.obj a) :=
  Functor.congr_obj sq a

theorem hsqm (sq : L ⋙ G = H ⋙ R) {a a' : A} (g : a ⟶ a') :
    G.map (L.map g) = eqToHom (hsq sq a) ≫ R.map (H.map g) ≫ eqToHom (hsq sq a').symm :=
  Functor.congr_hom sq g

noncomputable def ell (hR : IsDiscreteFibration R) (sq : L ⋙ G = H ⋙ R) {b : B}
    (s : StructuredArrow b L) :
    DiscreteLift R (H.obj s.right) (G.obj b) (G.map s.hom ≫ eqToHom (hsq sq s.right)) :=
  lft hR _ _ _

theorem ell_mor (hR : IsDiscreteFibration R) (sq : L ⋙ G = H ⋙ R) {b : B}
    {s s' : StructuredArrow b L} (g : s ⟶ s') : (ell hR sq s').src = (ell hR sq s).src := by
  have := lft_uniq hR (⟨(ell hR sq s).src, (ell hR sq s).obj_eq,
    (ell hR sq s).hom ≫ H.map g.right, by
      rw [R.map_comp, (ell hR sq s).map_eq, ← StructuredArrow.w g, G.map_comp, hsqm sq]
      simp⟩ : DiscreteLift R (H.obj s'.right) (G.obj b)
        (G.map s'.hom ≫ eqToHom (hsq sq s'.right)))
  exact (congrArg DiscreteLift.src this).symm

noncomputable def sel [L.Final] (b : B) : StructuredArrow b L :=
  (Functor.Final.out (F := L) b).is_nonempty.some

variable [L.Final]

noncomputable abbrev Kobj (hR : IsDiscreteFibration R) (sq : L ⋙ G = H ⋙ R) (b : B) : E :=
  (ell hR sq (sel b)).src

theorem Kobj_eq (hR : IsDiscreteFibration R) (sq : L ⋙ G = H ⋙ R) {b : B}
    (s : StructuredArrow b L) : Kobj hR sq b = (ell hR sq s).src := by
  have := Functor.Final.out (F := L) b
  exact constant_of_preserves_morphisms (fun s => (ell hR sq s).src)
    (fun _ _ g => (ell_mor hR sq g).symm) _ _

theorem objeq (hR : IsDiscreteFibration R) (sq : L ⋙ G = H ⋙ R) (b : B) :
    R.obj (Kobj hR sq b) = G.obj b := (ell hR sq (sel b)).obj_eq

noncomputable abbrev Klift (hR : IsDiscreteFibration R) (sq : L ⋙ G = H ⋙ R) {b b' : B}
    (β : b ⟶ b') :=
  lft hR (Kobj hR sq b') (G.obj b) (G.map β ≫ eqToHom (objeq hR sq b').symm)

theorem Klift_src (hR : IsDiscreteFibration R) (sq : L ⋙ G = H ⋙ R) {b b' : B} (β : b ⟶ b') :
    Kobj hR sq b = (Klift hR sq β).src := by
  have := lft_uniq hR (⟨(Klift hR sq β).src, (Klift hR sq β).obj_eq,
    (Klift hR sq β).hom ≫ (ell hR sq (sel b')).hom, by
      erw [R.map_comp, (Klift hR sq β).map_eq, (ell hR sq (sel b')).map_eq, G.map_comp]
      simp⟩ : DiscreteLift R (H.obj (sel (L := L) b').right) (G.obj b)
        (G.map (β ≫ (sel (L := L) b').hom) ≫ eqToHom (hsq sq (sel (L := L) b').right)))
  rw [Kobj_eq hR sq (StructuredArrow.mk (β ≫ (sel (L := L) b').hom))]
  exact (congrArg DiscreteLift.src this).symm

noncomputable def Kmap (hR : IsDiscreteFibration R) (sq : L ⋙ G = H ⋙ R) {b b' : B} (β : b ⟶ b') :
    Kobj hR sq b ⟶ Kobj hR sq b' :=
  eqToHom (Klift_src hR sq β) ≫ (Klift hR sq β).hom

theorem RK_map (hR : IsDiscreteFibration R) (sq : L ⋙ G = H ⋙ R) {b b' : B} (β : b ⟶ b') :
    R.map (Kmap hR sq β) = eqToHom (objeq hR sq b) ≫ G.map β ≫ eqToHom (objeq hR sq b').symm := by
  simp only [Kmap, R.map_comp, eqToHom_map, (Klift hR sq β).map_eq]
  simp

theorem Kmap_id (hR : IsDiscreteFibration R) (sq : L ⋙ G = H ⋙ R) (b : B) :
    Kmap hR sq (𝟙 b) = 𝟙 _ := by
  have := lft_uniq hR (⟨Kobj hR sq b, objeq hR sq b, 𝟙 _, by simp⟩ :
    DiscreteLift R (Kobj hR sq b) (G.obj b) (G.map (𝟙 b) ≫ eqToHom (objeq hR sq b).symm))
  have hh := dl_hom this.symm
  show eqToHom _ ≫ (Klift hR sq (𝟙 b)).hom = _
  rw [hh]
  simp

theorem Kmap_comp (hR : IsDiscreteFibration R) (sq : L ⋙ G = H ⋙ R) {b b' b'' : B}
    (β : b ⟶ b') (γ : b' ⟶ b'') :
    Kmap hR sq (β ≫ γ) = Kmap hR sq β ≫ Kmap hR sq γ := by
  have := lft_uniq hR (⟨Kobj hR sq b, objeq hR sq b, Kmap hR sq β ≫ Kmap hR sq γ, by
      rw [R.map_comp, RK_map, RK_map, G.map_comp]
      simp⟩ :
    DiscreteLift R (Kobj hR sq b'') (G.obj b) (G.map (β ≫ γ) ≫ eqToHom (objeq hR sq b'').symm))
  have hh := dl_hom this.symm
  show eqToHom _ ≫ (Klift hR sq (β ≫ γ)).hom = _
  rw [hh]
  simp

noncomputable def Kfun (hR : IsDiscreteFibration R) (sq : L ⋙ G = H ⋙ R) : B ⥤ E where
  obj := Kobj hR sq
  map := Kmap hR sq
  map_id := Kmap_id hR sq
  map_comp := Kmap_comp hR sq

theorem LK_obj (hR : IsDiscreteFibration R) (sq : L ⋙ G = H ⋙ R) (a : A) :
    Kobj hR sq (L.obj a) = H.obj a := by
  have := lft_uniq hR (⟨H.obj a, (hsq sq a).symm, 𝟙 _, by simp⟩ :
    DiscreteLift R (H.obj a) (G.obj (L.obj a)) (G.map (𝟙 (L.obj a)) ≫ eqToHom (hsq sq a)))
  rw [Kobj_eq hR sq (StructuredArrow.mk (Y := a) (𝟙 (L.obj a)))]
  exact (congrArg DiscreteLift.src this).symm

theorem LK (hR : IsDiscreteFibration R) (sq : L ⋙ G = H ⋙ R) : L ⋙ Kfun hR sq = H := by
  refine CategoryTheory.Functor.ext (LK_obj hR sq) ?_
  intro a a' g
  have := lft_uniq hR (⟨Kobj hR sq (L.obj a), objeq hR sq (L.obj a),
    eqToHom (LK_obj hR sq a) ≫ H.map g ≫ eqToHom (LK_obj hR sq a').symm, by
      rw [hsqm sq g]
      simp [eqToHom_map]⟩ :
    DiscreteLift R (Kobj hR sq (L.obj a')) (G.obj (L.obj a))
      (G.map (L.map g) ≫ eqToHom (objeq hR sq (L.obj a')).symm))
  have hh := dl_hom this.symm
  show eqToHom _ ≫ (Klift hR sq (L.map g)).hom = _
  rw [hh]
  simp
  rfl

theorem KR (hR : IsDiscreteFibration R) (sq : L ⋙ G = H ⋙ R) : Kfun hR sq ⋙ R = G :=
  CategoryTheory.Functor.ext (objeq hR sq) (fun _ _ β => RK_map hR sq β)

theorem chain5 {X X1 X2 Y Y1 : E} (f : X ⟶ Y) (a1 : X = X1) (a2 : X1 = X2) (a3 : X2 = X)
    (a4 : Y = Y1) (a5 : Y1 = Y) :
    f = eqToHom a1 ≫ eqToHom a2 ≫ eqToHom a3 ≫ f ≫ eqToHom a4 ≫ eqToHom a5 := by
  subst a1 a2 a4
  simp

theorem K_uniq (hR : IsDiscreteFibration R) (sq : L ⋙ G = H ⋙ R) (K' : B ⥤ E)
    (h1 : L ⋙ K' = H) (h2 : K' ⋙ R = G) : K' = Kfun hR sq := by
  have hobj : ∀ b, K'.obj b = Kobj hR sq b := by
    intro b
    have := lft_uniq hR (⟨K'.obj b, Functor.congr_obj h2 b,
      K'.map (sel (L := L) b).hom ≫ eqToHom (Functor.congr_obj h1 (sel (L := L) b).right), by
        have e := Functor.congr_hom h2 (sel (L := L) b).hom
        simp only [Functor.comp_map] at e
        rw [R.map_comp, e]
        simp [eqToHom_map]⟩ :
      DiscreteLift R (H.obj (sel (L := L) b).right) (G.obj b)
        (G.map (sel (L := L) b).hom ≫ eqToHom (hsq sq (sel (L := L) b).right)))
    exact congrArg DiscreteLift.src this
  refine CategoryTheory.Functor.ext hobj ?_
  intro b b' β
  have := lft_uniq hR (⟨K'.obj b, Functor.congr_obj h2 b, K'.map β ≫ eqToHom (hobj b'), by
      have e := Functor.congr_hom h2 β
      simp only [Functor.comp_map] at e
      rw [R.map_comp, e]
      simp [eqToHom_map]⟩ :
    DiscreteLift R (Kobj hR sq b') (G.obj b) (G.map β ≫ eqToHom (objeq hR sq b').symm))
  have hh := dl_hom this.symm
  show K'.map β = eqToHom _ ≫ (eqToHom _ ≫ (Klift hR sq β).hom) ≫ eqToHom _
  rw [hh]
  simp only [Category.assoc]
  exact chain5 _ _ _ _ _ _

end Part2

end OMA354741

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_354741.main := by
  refine ⟨fun C T _ _ F => OMA354741.part1 F, ?_⟩
  intro A B E D _ _ _ _ L R H G hL hR sq
  exact ⟨OMA354741.Kfun hR sq, ⟨OMA354741.LK hR sq, OMA354741.KR hR sq⟩,
    fun K' hK' => OMA354741.K_uniq hR sq K' hK'.1 hK'.2⟩
