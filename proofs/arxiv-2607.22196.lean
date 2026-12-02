import OMAStatements.S_arxiv_2607_22196
import Mathlib

open scoped Function in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_22196.main := by
  intro X F
  have : Infinite X := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact (Infinite.of_injective F F.injective).not_finite inferInstance
  let e := Infinite.natEmbedding X
  refine ⟨fun n => {e n}, fun n => Finset.singleton_nonempty _, fun i j hij => ?_⟩
  simp only [Function.onFun, Finset.disjoint_singleton]
  exact fun h => hij (e.injective h)
