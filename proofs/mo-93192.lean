import OMAStatements.S_mo_93192
import Mathlib

open Filter Set Topology in
theorem OMA.mo93192_aux (k : ℕ) : ∀ {E ι : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (U : Set E) (f : E → ι → ℝ),
    OMA.S_mo_93192.Bastiani k U f ↔ ∀ i : ι, OMA.S_mo_93192.Bastiani k U (fun x => f x i) := by
  induction k with
  | zero =>
    intro E ι _ _ _ U f
    simp only [OMA.S_mo_93192.Bastiani]
    exact continuousOn_pi
  | succ k ih =>
    intro E ι _ _ _ U f
    simp only [OMA.S_mo_93192.Bastiani]
    constructor
    · rintro ⟨hc, df, hd, hb⟩ i
      refine ⟨continuousOn_pi.mp hc i, fun p => df p i, ?_, (ih _ df).mp hb i⟩
      intro x hx v
      have := (hd x hx v)
      rw [tendsto_pi_nhds] at this
      simpa using this i
    · intro h
      choose hc df hd hb using h
      refine ⟨continuousOn_pi.mpr hc, fun p i => df i p, ?_, (ih _ _).mpr hb⟩
      intro x hx v
      rw [tendsto_pi_nhds]
      intro i
      simpa using hd i x hx v

theorem OMA.solution : type_of% @OMA.S_mo_93192.main := by
  intro E ι _ _ _ _ _ _ U _ f
  constructor
  · intro h i k
    exact (OMA.mo93192_aux k U f).mp (h k) i
  · intro h k
    exact (OMA.mo93192_aux k U f).mpr (fun i => h i k)
