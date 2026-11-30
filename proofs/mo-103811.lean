import OMAStatements.S_mo_103811
import Mathlib

open Set Cardinal Filter Topology

theorem closure_card_le {X : Type*} [TopologicalSpace X] [T2Space X] (S : Set X) :
    #(closure S) ≤ (2 : Cardinal) ^ (2 : Cardinal) ^ #S := by
  have hne : ∀ x : closure S, NeBot (𝓝[S] (x : X)) := fun x => mem_closure_iff_nhdsWithin_neBot.1 x.2
  let F : closure S → Ultrafilter X := fun x => @Ultrafilter.of _ (𝓝[S] (x : X)) (hne x)
  have hF : ∀ x, (F x : Filter X) ≤ 𝓝[S] (x : X) := fun x => @Ultrafilter.of_le _ _ (hne x)
  let f : closure S → Set (Set S) := fun x => {s | Subtype.val '' s ∈ F x}
  have hinj : Function.Injective f := by
    intro x y hxy
    have hsub : ∀ A : Set X, A ∈ F y → A ∈ F x := by
      intro A hA
      have hS : S ∈ F y := hF y self_mem_nhdsWithin
      have h1 : Subtype.val '' (Subtype.val ⁻¹' A : Set S) ∈ F y := by
        rw [Subtype.image_preimage_coe]; exact Filter.inter_mem hS hA
      have h2 : (Subtype.val ⁻¹' A : Set S) ∈ f y := h1
      rw [← hxy] at h2
      have h3 : Subtype.val '' (Subtype.val ⁻¹' A : Set S) ∈ F x := h2
      rw [Subtype.image_preimage_coe] at h3
      exact Filter.mem_of_superset h3 inter_subset_right
    have hle : (F x : Filter X) ≤ F y := fun A hA => hsub A hA
    apply Subtype.ext
    apply eq_of_nhds_neBot
    have : (F x : Filter X) ≤ 𝓝 (x : X) ⊓ 𝓝 (y : X) :=
      le_inf ((hF x).trans nhdsWithin_le_nhds) (hle.trans ((hF y).trans nhdsWithin_le_nhds))
    exact neBot_of_le this
  calc #(closure S) ≤ #(Set (Set S)) := mk_le_of_injective hinj
    _ = (2 : Cardinal) ^ (2 : Cardinal) ^ #S := by rw [mk_set, mk_set]

theorem OMA.solution : type_of% @OMA.S_mo_103811.main := by
  intro L M _ _ _ hM hcof G boundary hsucc
  have h1 : Order.succ #M ≤ (2 : Cardinal) ^ (2 : Cardinal) ^ #G :=
    hsucc.trans ((mk_le_mk_of_subset diff_subset).trans (closure_card_le G))
  refine ⟨h1, fun hSL => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h2 := hSL.two_power_lt (hSL.two_power_lt hlt)
  exact absurd (h1.trans_lt h2) (not_lt.2 (Order.le_succ _))
