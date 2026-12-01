import OMAStatements.S_mo_341502
import Mathlib

/-!
Counterexample on `X = ℝ` with Lebesgue measure.  The Liouville numbers form a dense `G_δ` set
of measure zero.  The map `φ(x) = x + max x 0` (identity on `(-∞, 0]`, doubling on `[0, ∞)`) is
continuous, injective and not affine, and it maps Liouville numbers to Liouville numbers.  So the
orbit of the Liouville numbers is contained in them and is null, and its complement has
infinite measure.
-/

namespace OMA.S_mo_341502.Proof

open OMA.S_mo_341502 MeasureTheory

noncomputable def φ (x : ℝ) : ℝ := x + max x 0

theorem φ_cont : Continuous φ := continuous_id.add (continuous_id.max continuous_const)

theorem φ_mono : StrictMono φ := by
  intro x y h
  unfold φ
  have := max_le_max h.le (le_refl (0 : ℝ))
  linarith

theorem φ_not_affine : ¬ ∃ g : ℝ →ᵃ[ℝ] ℝ, ∀ x, φ x = g x := by
  rintro ⟨g, hg⟩
  have h1 : g 1 - g 0 = g.linear (1 - 0) := by
    rw [← vsub_eq_sub, ← vsub_eq_sub, g.linearMap_vsub]
  have h2 : g 0 - g (-1) = g.linear (0 - (-1)) := by
    rw [← vsub_eq_sub, ← vsub_eq_sub, g.linearMap_vsub]
  have e : (1 : ℝ) - 0 = 0 - (-1) := by norm_num
  rw [e] at h1
  rw [← hg, ← hg] at h1 h2
  rw [← h2] at h1
  unfold φ at h1
  norm_num at h1

theorem φ_liouville {x : ℝ} (hx : Liouville x) : Liouville (φ x) := by
  unfold φ
  by_cases h : x ≤ 0
  · rw [max_eq_right h, add_zero]; exact hx
  · push Not at h
    rw [max_eq_left h.le, show x + x = ((2 : ℕ) : ℝ) * x by push_cast; ring]
    rw [← forall_liouvilleWith_iff]
    intro p
    exact (hx.liouvilleWith p).nat_mul (by norm_num)

theorem orb_subset : orb φ {x | Liouville x} ⊆ {x | Liouville x} := by
  intro y hy
  simp only [orb, Set.mem_iUnion, Set.mem_range] at hy
  obtain ⟨a, ha, n, rfl⟩ := hy
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact φ_liouville ih

end OMA.S_mo_341502.Proof

open OMA.S_mo_341502 OMA.S_mo_341502.Proof MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341502.main) := by
  intro h
  have h0 := h ℝ φ φ_mono.injective φ_cont φ_not_affine {x | Liouville x} dense_liouville
    IsGδ.setOf_liouville volume (fun x => Real.volume_singleton)
    (fun U hU hne => hU.measure_pos volume hne)
  have hnull : volume (orb φ {x | Liouville x}) = 0 :=
    measure_mono_null orb_subset volume_setOf_liouville
  have huniv : volume (Set.univ : Set ℝ) ≤ 0 := by
    calc volume (Set.univ : Set ℝ)
        = volume (orb φ {x | Liouville x} ∪ (orb φ {x | Liouville x})ᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ volume (orb φ {x | Liouville x}) + volume (orb φ {x | Liouville x})ᶜ :=
          measure_union_le _ _
      _ = 0 := by rw [hnull, h0, add_zero]
  rw [Real.volume_univ] at huniv
  exact absurd huniv (by simp)
