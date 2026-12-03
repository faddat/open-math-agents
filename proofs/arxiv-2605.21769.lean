import OMAStatements.S_arxiv_2605_21769
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_21769.main := by
  intro n hn l hl1 hl0
  have ht : 0 < 1 + l := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / (1 + l) := ⟨_, rfl⟩
  have hs : l / (1 + l) = 1 - u := by rw [hu]; field_simp; ring
  have hu1 : 1 < u := by rw [hu, lt_div_iff₀ ht]; linarith
  have hg : ∀ p, OMA.S_arxiv_2605_21769.gamma0 n l p
      = ((n:ℝ) - u) * p^2 - ((n:ℝ) - 2 + 3*u) * p - 2 := by
    intro p; unfold OMA.S_arxiv_2605_21769.gamma0; rw [hu]; field_simp; ring
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have h1 : OMA.S_arxiv_2605_21769.gamma0 n l 1 = -4 * u := by rw [hg]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hu]; ring
  · intro hl p hp
    have h2 : (n:ℝ) * (1 + l) ≤ 1 := by
      have h3 : 1 + l ≤ 1 / (n:ℝ) := by linarith
      have := mul_le_mul_of_nonneg_left h3 (le_of_lt hnpos)
      rwa [mul_one_div_cancel (ne_of_gt hnpos)] at this
    have hA : (n:ℝ) ≤ u := by rw [hu, le_div_iff₀ ht]; linarith
    rw [hg]
    have : ((n:ℝ) - u) * p^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg p)
    have : 0 < ((n:ℝ) - 2 + 3*u) * p := mul_pos (by linarith) (by linarith)
    linarith
  · intro hl
    have h2 : 1 < (n:ℝ) * (1 + l) := by
      have h3 : 1 / (n:ℝ) < 1 + l := by linarith
      have := mul_lt_mul_of_pos_left h3 hnpos
      rwa [mul_one_div_cancel (ne_of_gt hnpos)] at this
    have hA : u < (n:ℝ) := by rw [hu, div_lt_iff₀ ht]; linarith
    obtain ⟨A, hAdef⟩ : ∃ A, A = (n:ℝ) - u := ⟨_, rfl⟩
    obtain ⟨B, hBdef⟩ : ∃ B, B = (n:ℝ) - 2 + 3*u := ⟨_, rfl⟩
    have hApos : 0 < A := by rw [hAdef]; linarith
    have hBpos : 0 < B := by rw [hBdef]; linarith
    have hg' : ∀ p, OMA.S_arxiv_2605_21769.gamma0 n l p = A * p^2 - B * p - 2 := by
      intro p; rw [hg, hAdef, hBdef]
    obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (B^2 + 8*A) := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by rw [hsdef]; exact Real.sqrt_nonneg _
    have hs2 : s^2 = B^2 + 8*A := by rw [hsdef]; exact Real.sq_sqrt (by positivity)
    obtain ⟨q, hqdef⟩ : ∃ q, q = (B + s) / (2*A) := ⟨_, rfl⟩
    have hqpos : 0 < q := by rw [hqdef]; positivity
    have hq0 : A * q^2 - B * q - 2 = 0 := by
      rw [hqdef]; field_simp; nlinarith [hs2]
    have hBq : B = A * q - 2 / q := by
      field_simp; linarith
    have hfac : ∀ p, A * p^2 - B * p - 2 = A * (p - q) * (p + 2 / (A * q)) := by
      intro p; rw [hBq]; field_simp; ring
    have hq1 : 1 < q := by
      by_contra hc
      push Not at hc
      have hneg : OMA.S_arxiv_2605_21769.gamma0 n l 1 < 0 := by rw [h1]; linarith
      rw [hg', hfac] at hneg
      have : 0 ≤ A * (1 - q) * (1 + 2 / (A * q)) :=
        mul_nonneg (mul_nonneg hApos.le (by linarith)) (by positivity)
      linarith
    refine ⟨q, ⟨hqpos, by rw [hg']; exact hq0, ?_⟩, hq1, ?_⟩
    · intro r hr hr0
      rw [hg', hfac] at hr0
      have hpos : 0 < r + 2 / (A * q) := by positivity
      rcases mul_eq_zero.mp hr0 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · linarith
        · linarith
      · linarith
    · intro p hp1 hpq
      rw [hg', hfac]
      have hpos : 0 < p + 2 / (A * q) := by
        have : 0 < 2 / (A * q) := by positivity
        linarith
      have : A * (p - q) < 0 := mul_neg_of_pos_of_neg hApos (by linarith)
      exact mul_neg_of_neg_of_pos this hpos
