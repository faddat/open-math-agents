import OMAStatements.S_arxiv_2406_16760
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_16760.main := by
  intro V W _ _ _ _ _ _ U hdim hinj
  by_contra hlt
  push Not at hlt
  have hU : 1 < Module.finrank ℂ U := by omega
  obtain ⟨x, hx⟩ : ∃ x : U, x ≠ 0 := by
    have : 0 < Module.finrank ℂ U := by omega
    obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero).1 this
    exact ⟨x, hx⟩
  obtain ⟨y, hxy⟩ := exists_linearIndependent_pair_of_one_lt_finrank hU hx
  have hx' : (x : V →ₗ[ℂ] W) ≠ 0 := by
    intro h; apply hx; exact Subtype.ext h
  have hinjx : Function.Injective (x : V →ₗ[ℂ] W) := hinj x x.2 hx'
  have hsurjx : Function.Surjective (x : V →ₗ[ℂ] W) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinjx
  let e := LinearEquiv.ofBijective (x : V →ₗ[ℂ] W) ⟨hinjx, hsurjx⟩
  have hW : Nontrivial W := by
    by_contra hW
    rw [not_nontrivial_iff_subsingleton] at hW
    apply hx'
    ext v
    exact Subsingleton.elim _ _
  let f : Module.End ℂ W := (y : V →ₗ[ℂ] W) ∘ₗ (e.symm : W →ₗ[ℂ] V)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  have hfw : f w = c • w := hw.apply_eq_smul
  have hw0 : w ≠ 0 := hw.2
  set v := e.symm w with hv
  have hv0 : v ≠ 0 := by
    intro h; apply hw0
    have : e v = w := e.apply_symm_apply w
    rw [h, map_zero] at this; exact this.symm
  have hxv : (x : V →ₗ[ℂ] W) v = w := e.apply_symm_apply w
  have hyv : (y : V →ₗ[ℂ] W) v = c • w := hfw
  let z : U := y - c • x
  have hz : (z : V →ₗ[ℂ] W) v = 0 := by
    simp only [z, Submodule.coe_sub, Submodule.coe_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, hxv, hyv, sub_self]
  have hz0 : (z : V →ₗ[ℂ] W) = 0 := by
    by_contra hne
    have := hinj z z.2 hne
    exact hv0 (this (hz.trans (map_zero _).symm))
  have hz0' : z = 0 := Subtype.ext hz0
  have := LinearIndependent.pair_iff.1 hxy (-c) 1 (by
    simp only [z] at hz0'
    rw [neg_smul, one_smul, add_comm, ← sub_eq_add_neg]
    exact hz0')
  exact one_ne_zero this.2
