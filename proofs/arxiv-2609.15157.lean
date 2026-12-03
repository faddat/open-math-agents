import OMAStatements.S_arxiv_2609_15157
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_15157.main := by
  intro P γ hP hsum
  intro v
  set μ : ℝ := ∑ p ∈ P, (p : ℝ) * γ p ^ 2 with hμ
  clear_value μ
  have hv : v = ∑ p ∈ P, γ p ^ 2 * ((p : ℝ) - μ) ^ 2 := by
    have e : ∑ p ∈ P, γ p ^ 2 * ((p : ℝ) - μ) ^ 2 =
        ∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2 - 2 * μ * ∑ p ∈ P, (p : ℝ) * γ p ^ 2 +
          μ ^ 2 * ∑ p ∈ P, γ p ^ 2 := by
      rw [Finset.sum_congr rfl (fun p _ => show γ p ^ 2 * ((p : ℝ) - μ) ^ 2 =
        (p : ℝ) ^ 2 * γ p ^ 2 - 2 * μ * ((p : ℝ) * γ p ^ 2) + μ ^ 2 * γ p ^ 2 by ring),
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [e, hsum, ← hμ]
    rw [show v = (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - (∑ p ∈ P, (p : ℝ) * γ p ^ 2) ^ 2 from rfl, ← hμ]
    ring
  have hnn : ∀ p ∈ P, 0 ≤ γ p ^ 2 * ((p : ℝ) - μ) ^ 2 := fun p _ => by positivity
  refine ⟨hv ▸ Finset.sum_nonneg hnn, ?_⟩
  constructor
  · intro h0
    rw [hv, Finset.sum_eq_zero_iff_of_nonneg hnn] at h0
    have hall : ∀ p ∈ P, (p : ℝ) = μ := by
      intro p hp
      have := h0 p hp
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (hP p hp).2.2.ne'
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
        linarith
    have hne : P.Nonempty := by
      rcases P.eq_empty_or_nonempty with h | h
      · rw [h] at hsum; simp at hsum
      · exact h
    obtain ⟨p, hp⟩ := hne
    refine ⟨p, ?_⟩
    ext q
    simp only [Finset.mem_singleton]
    constructor
    · intro hq
      have := (hall q hq).trans (hall p hp).symm
      exact_mod_cast this
    · rintro rfl; exact hp
  · rintro ⟨p, rfl⟩
    rw [hv]
    have h1 : γ p ^ 2 = 1 := by simpa using hsum
    have h2 : μ = p := by rw [hμ]; simp [h1]
    simp [h2]
