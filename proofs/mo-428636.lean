import OMAStatements.S_mo_428636
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_428636.main := by
  intro D
  refine ⟨fun i => inferInstance, fun z => D.ι_jointly_surjective z,
    fun i j x y => D.ι_eq_iff i j x y, ?_⟩
  intro Y g hg
  refine ⟨Multicoequalizer.desc D.diagram _ g (fun b => ?_),
    fun i => Multicoequalizer.π_desc _ _ _ _ _, ?_⟩
  · obtain ⟨i, j⟩ := b
    have := hg i j
    simp only [Category.assoc] at this ⊢
    exact this
  · intro h hh
    apply Multicoequalizer.hom_ext
    intro i
    exact (hh i).trans (Multicoequalizer.π_desc D.diagram Y g _ i).symm
