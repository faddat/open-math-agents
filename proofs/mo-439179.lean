import OMAStatements.S_mo_439179
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_439179.main := by
  intro X _ _ f hf
  have hx : ∀ x : X, ∃ r > 0, Metric.ball x r = {x} := by
    intro x
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({x} : Set X)) x rfl
    exact ⟨ε, hε, Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hε))⟩
  choose r hr0 hr using hx
  refine ⟨r, fun x => ⟨hr0 x, hr x⟩, ?_⟩
  simp only [hr, Metric.diam_singleton]
  apply Finset.sum_eq_zero
  intro x _
  exact Real.zero_rpow (hf x).ne'
