import OMAStatements.S_arxiv_2107_00311
import Mathlib

open Set TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_00311.main := by
  intro M _ _ r hr
  obtain ⟨S, hS⟩ := zorn_subset {T : Set M | T.Pairwise (fun x y => r ≤ dist x y)} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    show (⋃₀ c).Pairwise _
    rw [pairwise_sUnion hchain.directedOn]
    exact fun a ha => hc ha)
  have hP : S.Pairwise (fun x y => r ≤ dist x y) := hS.prop
  refine ⟨S, hS, ?_, ?_, ?_⟩
  · obtain ⟨D, hDc, hDd⟩ := exists_countable_dense M
    have hex : ∀ x : M, ∃ d ∈ D, dist d x < r / 2 := by
      intro x
      obtain ⟨d, hd1, hd2⟩ := Metric.dense_iff.mp hDd x (r / 2) (by linarith)
      exact ⟨d, hd2, hd1⟩
    choose f hfD hfd using hex
    apply MapsTo.countable_of_injOn (f := f) (t := D) (fun x _ => hfD x) _ hDc
    intro x hx y hy hxy
    by_contra hne
    have h1 := hP hx hy hne
    have h2 := hfd x
    have h3 := hfd y
    rw [hxy] at h2
    have := dist_triangle_left x y (f y)
    linarith
  · apply eq_univ_of_forall
    intro y
    by_contra hy
    simp only [mem_iUnion, Metric.mem_ball, not_exists] at hy
    have hins : (insert y S).Pairwise (fun x y => r ≤ dist x y) := by
      intro a ha b hb hab
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · have := hy b hb; push Not at this; exact this
      · have := hy a ha; push Not at this; rwa [dist_comm]
      · exact hP ha hb hab
    have hyS : y ∈ S := by
      have := hS.eq_of_subset hins (subset_insert y S)
      rw [this]; exact mem_insert y S
    have := hy y hyS
    simp [hr] at this
  · intro x hx y hy hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz1 hz2
    rw [Metric.mem_ball, dist_comm] at hz1 hz2
    have h1 : r ≤ dist x y := hP hx hy hne
    have := dist_triangle_right x y z
    linarith
