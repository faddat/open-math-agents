import OMAStatements.S_mo_64417
import Mathlib

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_64417.main := by
  intro n A μ ⟨x, hx0, hx⟩
  set W := OMA.S_mo_64417.numericalRange A with hW
  have hball : ∀ z ∈ W, ‖z‖ ≤ ‖A‖ := by
    rintro z ⟨y, hy, rfl⟩
    calc ‖⟪y, A y⟫_ℂ‖ ≤ ‖y‖ * ‖A y‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖A‖ * ‖y‖) := by gcongr; exact A.le_opNorm y
      _ = ‖A‖ := by rw [hy]; ring
  have hxn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx0
  have hmem : μ ∈ W := by
    refine ⟨((‖x‖ : ℂ)⁻¹) • x, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)
    · rw [map_smul, hx, inner_smul_left, inner_smul_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K]
      simp only [map_inv₀, Complex.conj_ofReal]
      field_simp
      first
        | ring1
        | (rw [mul_comm]; rfl)
        | (rw [mul_comm]; exact rfl)
        | (norm_cast; ring1)
        | (push_cast; ring1)
        | simp [mul_comm]
  have hμA : ‖μ‖ ≤ ‖A‖ := hball μ hmem
  set s := ‖A‖ - ‖μ‖ with hs
  set d : ℂ := if μ = 0 then 1 else μ / (‖μ‖ : ℂ) with hd
  have hdn : ‖d‖ = 1 := by
    by_cases h : μ = 0
    · simp [d, h]
    · simp [d, h]
  have hq : ∀ t : ℝ, 0 ≤ t → ‖μ + (t : ℂ) * d‖ = ‖μ‖ + t := by
    intro t ht
    by_cases h : μ = 0
    · simp [d, h, abs_of_nonneg ht]
    · have hμn : (‖μ‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 h
      have hμc : (‖μ‖ : ℂ) ≠ 0 := by exact_mod_cast hμn
      have e : μ + (t : ℂ) * d = (((‖μ‖ + t) / ‖μ‖ : ℝ) : ℂ) * μ := by
        simp only [d, h, if_false]
        push_cast
        field_simp
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      field_simp
  set f : ℝ → ℂ := fun t => μ + (t : ℂ) * d with hf
  have hcont : Continuous f := by fun_prop
  by_contra hcon
  push Not at hcon
  set ε := (Metric.infDist μ (frontier W) - s) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hS : IsPreconnected (f '' Set.Icc 0 (s + ε)) :=
    isPreconnected_Icc.image f hcont.continuousOn
  have hcl : ∀ z ∈ closure W, ‖z‖ ≤ ‖A‖ := by
    intro z hz
    have : closure W ⊆ Metric.closedBall 0 ‖A‖ :=
      closure_minimal (fun z hz => by simpa using hball z hz) Metric.isClosed_closedBall
    simpa using this hz
  have hnf : ∀ z ∈ f '' Set.Icc 0 (s + ε), z ∉ frontier W := by
    rintro z ⟨t, ht, rfl⟩ hz
    have h1 := Metric.infDist_le_dist_of_mem (x := μ) hz
    have h2 : dist μ (f t) = t := by
      rw [dist_eq_norm, hf]
      simp only [sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real, hdn, mul_one,
        Real.norm_of_nonneg ht.1]
    linarith [ht.2]
  rw [isPreconnected_iff_subset_of_disjoint] at hS
  have hsub : f '' Set.Icc 0 (s + ε) ⊆ interior W ∪ (closure W)ᶜ := by
    intro z hz
    by_cases hc : z ∈ closure W
    · left
      by_contra hi
      exact hnf z hz ⟨hc, hi⟩
    · right; exact hc
  have hdisj : f '' Set.Icc 0 (s + ε) ∩ (interior W ∩ (closure W)ᶜ) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hi hc
    exact hc (interior_subset.trans subset_closure hi)
  rcases hS (interior W) (closure W)ᶜ isOpen_interior isClosed_closure.isOpen_compl hsub hdisj
    with h | h
  · have hq' : f (s + ε) ∈ f '' Set.Icc 0 (s + ε) := ⟨s + ε, ⟨by linarith, le_refl _⟩, rfl⟩
    have := hcl _ (interior_subset.trans subset_closure (h hq'))
    rw [hf] at this
    simp only at this
    rw [hq _ (by linarith)] at this
    linarith
  · have h0 : f 0 ∈ f '' Set.Icc 0 (s + ε) := ⟨0, ⟨le_refl _, by linarith⟩, rfl⟩
    have := h h0
    simp only [hf, Complex.ofReal_zero, zero_mul, add_zero, Set.mem_compl_iff] at this
    exact this (subset_closure hmem)
