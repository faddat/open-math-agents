import OMAStatements.S_mo_449623
import Mathlib

open OMA.S_mo_449623

namespace MO449623Proof

universe u

/-- Some space where the inclusion between the two words fails. -/
def Wit (p : List Bool × List Bool) : Prop :=
  ∃ (Y : Type u) (s : TopologicalSpace Y), ¬ @IncludedOn Y s p.1 p.2

noncomputable def sp (p : List Bool × List Bool) : Σ Y : Type u, TopologicalSpace Y := by
  classical
  exact if h : Wit.{u} p then ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩
    else ⟨PUnit, ⊥⟩

lemma sp_spec (p : List Bool × List Bool) (h : Wit.{u} p) :
    ¬ @IncludedOn (sp.{u} p).1 (sp.{u} p).2 p.1 p.2 := by
  classical
  have e : sp.{u} p = ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩ := by
    unfold sp; rw [dif_pos h]
  rw [e]
  exact Classical.choose_spec (Classical.choose_spec h)

noncomputable instance (p : List Bool × List Bool) : TopologicalSpace (sp.{u} p).1 := (sp p).2

abbrev Big : Type u := Σ p : List Bool × List Bool, (sp.{u} p).1

lemma preimage_word (p : List Bool × List Bool) (w : List Bool) (A : Set Big.{u}) :
    Sigma.mk p ⁻¹' wordAction w A = wordAction w (Sigma.mk p ⁻¹' A) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false =>
      simp only [wordAction]
      rw [(isOpenMap_sigmaMk (σ := fun p => (sp.{u} p).1)).preimage_closure_eq_closure_preimage
        continuous_sigmaMk, ih]
    | true =>
      simp only [wordAction]
      rw [Set.preimage_compl, ih]

end MO449623Proof

open MO449623Proof in
theorem OMA.solution : type_of% @OMA.S_mo_449623.main := by
  refine ⟨Big, inferInstance, fun v w => ⟨fun h => h _ _, fun h Y s => ?_⟩⟩
  by_contra hn
  have hw : Wit (v, w) := ⟨Y, s, hn⟩
  apply sp_spec (v, w) hw
  intro A
  have h1 := Set.preimage_mono (f := Sigma.mk (v, w)) (h (Sigma.mk (v, w) '' A))
  rwa [preimage_word, preimage_word, Set.preimage_image_eq _ sigma_mk_injective] at h1
