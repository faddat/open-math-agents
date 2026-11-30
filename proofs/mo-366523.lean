import OMAStatements.S_mo_366523
import Mathlib

open OMA.S_mo_366523

instance mo366523_ct : Countable (CofiniteTopology ℕ) := Countable.of_equiv ℕ CofiniteTopology.of

instance mo366523_cpt : CompactSpace (CofiniteTopology ℕ) :=
  ⟨TopologicalSpace.NoetherianSpace.isCompact _⟩

instance mo366523_sc : SecondCountableTopology (CofiniteTopology ℕ) := by
  refine ⟨⟨{s | IsOpen s}, ?_, (TopologicalSpace.generateFrom_setOfPred_isOpen _).symm⟩⟩
  have h : {s : Set (CofiniteTopology ℕ) | IsOpen s} ⊆
      insert ∅ (compl '' {t : Set (CofiniteTopology ℕ) | t.Finite}) := by
    intro s hs
    rcases CofiniteTopology.isOpen_iff'.1 hs with h | h
    · exact Or.inl h
    · exact Or.inr ⟨sᶜ, h, compl_compl s⟩
  refine Set.Countable.mono h (Set.Countable.insert _ (Set.Countable.image ?_ _))
  exact (Set.countable_ofPred_finite_subset (s := (Set.univ : Set (CofiniteTopology ℕ)))
    Set.countable_univ).mono
    (fun t (ht : t.Finite) => (⟨ht, Set.subset_univ t⟩ : t.Finite ∧ t ⊆ Set.univ))

theorem OMA.solution : type_of% @OMA.S_mo_366523.main :=
  ⟨⟨inferInstance, inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance, inferInstance⟩⟩
