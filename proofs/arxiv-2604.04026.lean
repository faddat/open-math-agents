import OMAStatements.S_arxiv_2604_04026
import Mathlib

namespace OMA.P_arxiv_2604_04026

theorem L1 (M lo hi x y z : ℝ) (h1 : lo ≤ x) (h2 : x ≤ hi)
    (hl : (lo + y - z) ^ 2 - 4 * lo * y ≤ M) (hh : (hi + y - z) ^ 2 - 4 * hi * y ≤ M) :
    (x + y - z) ^ 2 - 4 * x * y ≤ M := by
  rcases le_or_gt (x + lo + 2 * (y - z) - 4 * y) 0 with h | h
  · nlinarith
  · nlinarith

theorem L2 (M lo hi x y z : ℝ) (h1 : lo ≤ y) (h2 : y ≤ hi)
    (hl : (x + lo - z) ^ 2 - 4 * x * lo ≤ M) (hh : (x + hi - z) ^ 2 - 4 * x * hi ≤ M) :
    (x + y - z) ^ 2 - 4 * x * y ≤ M := by
  rcases le_or_gt (y + lo + 2 * (x - z) - 4 * x) 0 with h | h
  · nlinarith
  · nlinarith

theorem L3 (M lo hi x y z : ℝ) (h1 : lo ≤ z) (h2 : z ≤ hi)
    (hl : (x + y - lo) ^ 2 - 4 * x * y ≤ M) (hh : (x + y - hi) ^ 2 - 4 * x * y ≤ M) :
    (x + y - z) ^ 2 - 4 * x * y ≤ M := by
  rcases le_or_gt (z + lo - 2 * (x + y)) 0 with h | h
  · nlinarith
  · nlinarith

theorem cube (c x y z : ℝ) (hc : 0 ≤ c) (hx0 : 0 ≤ x) (hx : x ≤ c) (hy0 : 0 ≤ y) (hy : y ≤ c)
    (hz0 : 0 ≤ z) (hz : z ≤ c) : (x + y - z) ^ 2 - 4 * x * y ≤ c ^ 2 := by
  apply L3 _ 0 c x y z hz0 hz
  · apply L2 _ 0 c x y 0 hy0 hy
    · apply L1 _ 0 c x 0 0 hx0 hx <;> nlinarith
    · apply L1 _ 0 c x c 0 hx0 hx <;> nlinarith
  · apply L2 _ 0 c x y c hy0 hy
    · apply L1 _ 0 c x 0 c hx0 hx <;> nlinarith
    · apply L1 _ 0 c x c c hx0 hx <;> nlinarith

theorem amgm (s P : ℝ) (hs : 0 ≤ s) (hP0 : 0 ≤ P) (hP : P ≤ 2 * s) :
    4 * s * ((2 * s - P) * (2 * s + P) ^ 2) ≤ 1024 * (s ^ 2) ^ 2 / 27 := by
  have : 0 ≤ 4 * s * ((2 * s + P - 8 * s / 3) ^ 2 * (2 * s + P + 4 * s / 3)) := by positivity
  nlinarith

theorem vtxA (s a₁ a₂ b₂ b₃ : ℝ) (hs0 : 0 ≤ s) (h1a : 0 ≤ a₁) (h1b : a₁ ≤ s) (h2a : 0 ≤ a₂)
    (hb2s : b₂ ^ 2 = s ^ 2 - a₂ ^ 2) (hb3s : b₃ ^ 2 ≤ s ^ 2) :
    (a₁ + a₂) ^ 2 + (b₂ + b₃) ^ 2 ≤ 6 * s ^ 2 := by
  nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (b₂ - b₃)]

theorem main4 (s a₁ a₂ a₃ b₂ b₃ : ℝ) (hs0 : 0 ≤ s) (h1a : 0 ≤ a₁) (h1b : a₁ ≤ s) (h2a : 0 ≤ a₂)
    (h2b : a₂ ≤ s) (h3a : 0 ≤ a₃) (h3b : a₃ ≤ s)
    (hb2s : b₂ ^ 2 = s ^ 2 - a₂ ^ 2) (hb3s : b₃ ^ 2 = s ^ 2 - a₃ ^ 2) :
    ((a₁ + a₂) ^ 2 + (a₁ + a₃) ^ 2 - -(b₂ + b₃) ^ 2) ^ 2 - 4 * (a₁ + a₂) ^ 2 * (a₁ + a₃) ^ 2
      ≤ 1024 * (s ^ 2) ^ 2 / 27 := by
  have hQW : (b₂ + b₃) ^ 2 ≤ 2 * (2 * s ^ 2 - a₂ ^ 2 - a₃ ^ 2) := by nlinarith [sq_nonneg (b₂ - b₃)]
  have step1 : ((a₁ + a₂) ^ 2 + (a₁ + a₃) ^ 2 - -(b₂ + b₃) ^ 2) ^ 2 - 4 * (a₁ + a₂) ^ 2 * (a₁ + a₃) ^ 2
      ≤ ((a₁ + a₂) ^ 2 + (a₁ + a₃) ^ 2 + 2 * (2 * s ^ 2 - a₂ ^ 2 - a₃ ^ 2)) ^ 2
        - 4 * (a₁ + a₂) ^ 2 * (a₁ + a₃) ^ 2 := by
    have : 0 ≤ (a₁ + a₂) ^ 2 + (a₁ + a₃) ^ 2 + (b₂ + b₃) ^ 2 := by positivity
    nlinarith
  have e : ((a₁ + a₂) ^ 2 + (a₁ + a₃) ^ 2 + 2 * (2 * s ^ 2 - a₂ ^ 2 - a₃ ^ 2)) ^ 2
        - 4 * (a₁ + a₂) ^ 2 * (a₁ + a₃) ^ 2
      = (4 * s ^ 2 - (a₂ + a₃) ^ 2) * (4 * a₁ ^ 2 + 4 * a₁ * (a₂ + a₃) + 4 * s ^ 2 - (a₂ - a₃) ^ 2) := by
    ring
  have f1 : 0 ≤ 4 * s ^ 2 - (a₂ + a₃) ^ 2 := by nlinarith
  have f2 : 4 * a₁ ^ 2 + 4 * a₁ * (a₂ + a₃) + 4 * s ^ 2 - (a₂ - a₃) ^ 2
      ≤ 4 * s * (2 * s + (a₂ + a₃)) := by nlinarith [sq_nonneg (a₂ - a₃)]
  have f3 := mul_le_mul_of_nonneg_left f2 f1
  have f4 := amgm s (a₂ + a₃) hs0 (by positivity) (by linarith)
  have e2 : (4 * s ^ 2 - (a₂ + a₃) ^ 2) * (4 * s * (2 * s + (a₂ + a₃)))
      = 4 * s * ((2 * s - (a₂ + a₃)) * (2 * s + (a₂ + a₃)) ^ 2) := by ring
  linarith

theorem core (s a₁ a₂ a₃ b₂ b₃ k₁ k₂ k₃ : ℝ) (hs0 : 0 ≤ s) (h1a : 0 ≤ a₁) (h1b : a₁ ≤ s)
    (h2a : 0 ≤ a₂) (h2b : a₂ ≤ s) (h3a : 0 ≤ a₃) (h3b : a₃ ≤ s)
    (hb2s : b₂ ^ 2 = s ^ 2 - a₂ ^ 2) (hb3s : b₃ ^ 2 = s ^ 2 - a₃ ^ 2)
    (hk1a : 0 ≤ k₁) (hk1b : k₁ ≤ (a₁ + a₂) ^ 2) (hk2a : 0 ≤ k₂) (hk2b : k₂ ≤ (a₁ + a₃) ^ 2)
    (hk3a : -(b₂ + b₃) ^ 2 ≤ k₃) (hk3b : k₃ ≤ (a₂ + a₃) ^ 2) :
    (k₁ + k₂ - k₃) ^ 2 - 4 * k₁ * k₂ ≤ 1024 * (s ^ 2) ^ 2 / 27 := by
  have s1 : a₁ ^ 2 ≤ s ^ 2 := by nlinarith
  have s2 : a₂ ^ 2 ≤ s ^ 2 := by nlinarith
  have s3 : a₃ ^ 2 ≤ s ^ 2 := by nlinarith
  have hQ0 : 0 ≤ (b₂ + b₃) ^ 2 := by positivity
  have hQ4 : (b₂ + b₃) ^ 2 ≤ 4 * s ^ 2 := by nlinarith [sq_nonneg (b₂ - b₃)]
  have hpQ := vtxA s a₁ a₂ b₂ b₃ hs0 h1a h1b h2a hb2s (by nlinarith)
  have hqQ := vtxA s a₁ a₃ b₃ b₂ hs0 h1a h1b h3a hb3s (by nlinarith)
  have hp4 : (a₁ + a₂) ^ 2 ≤ 4 * s ^ 2 := by nlinarith [sq_nonneg (a₁ - a₂)]
  have hq4 : (a₁ + a₃) ^ 2 ≤ 4 * s ^ 2 := by nlinarith [sq_nonneg (a₁ - a₃)]
  have hr4 : (a₂ + a₃) ^ 2 ≤ 4 * s ^ 2 := by nlinarith [sq_nonneg (a₂ - a₃)]
  have hs4 : (4 * s ^ 2) ^ 2 ≤ 1024 * (s ^ 2) ^ 2 / 27 := by nlinarith [sq_nonneg s]
  have h36 : (6 * s ^ 2) ^ 2 ≤ 1024 * (s ^ 2) ^ 2 / 27 := by nlinarith [sq_nonneg s]
  apply L3 _ (-(b₂ + b₃) ^ 2) ((a₂ + a₃) ^ 2) k₁ k₂ k₃ hk3a hk3b
  · apply L2 _ 0 ((a₁ + a₃) ^ 2) k₁ k₂ _ hk2a hk2b
    · apply L1 _ 0 ((a₁ + a₂) ^ 2) k₁ 0 _ hk1a hk1b
      · have : (0 + 0 - -(b₂ + b₃) ^ 2) ^ 2 - 4 * 0 * 0 = ((b₂ + b₃) ^ 2) ^ 2 := by ring
        rw [this]; exact le_trans (pow_le_pow_left₀ hQ0 hQ4 2) hs4
      · have : ((a₁ + a₂) ^ 2 + 0 - -(b₂ + b₃) ^ 2) ^ 2 - 4 * (a₁ + a₂) ^ 2 * 0
            = ((a₁ + a₂) ^ 2 + (b₂ + b₃) ^ 2) ^ 2 := by ring
        rw [this]; exact le_trans (pow_le_pow_left₀ (by positivity) hpQ 2) h36
    · apply L1 _ 0 ((a₁ + a₂) ^ 2) k₁ ((a₁ + a₃) ^ 2) _ hk1a hk1b
      · have : (0 + (a₁ + a₃) ^ 2 - -(b₂ + b₃) ^ 2) ^ 2 - 4 * 0 * (a₁ + a₃) ^ 2
            = ((a₁ + a₃) ^ 2 + (b₃ + b₂) ^ 2) ^ 2 := by ring
        rw [this]; exact le_trans (pow_le_pow_left₀ (by positivity) hqQ 2) h36
      · exact main4 s a₁ a₂ a₃ b₂ b₃ hs0 h1a h1b h2a h2b h3a h3b hb2s hb3s
  · exact le_trans (cube (4 * s ^ 2) k₁ k₂ ((a₂ + a₃) ^ 2) (by positivity) hk1a (by linarith)
      hk2a (by linarith) (by positivity) hr4) hs4

end OMA.P_arxiv_2604_04026

open OMA.P_arxiv_2604_04026 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_04026.main := by
  intro σ hσ a₁ a₂ a₃ k₁ k₂ k₃ h1 h2 h3 hk1 hk2 hk3
  obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 ≤ s ∧ σ = s ^ 2 := ⟨√σ, Real.sqrt_nonneg _, (Real.sq_sqrt hσ.le).symm⟩
  rw [Real.sqrt_sq hs0] at h1 h2 h3
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  obtain ⟨h3a, h3b⟩ := h3
  have hb2s : √(s ^ 2 - a₂ ^ 2) ^ 2 = s ^ 2 - a₂ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hb3s : √(s ^ 2 - a₃ ^ 2) ^ 2 = s ^ 2 - a₃ ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [sub_nonneg]
  exact core s a₁ a₂ a₃ _ _ k₁ k₂ k₃ hs0 h1a h1b h2a h2b h3a h3b hb2s hb3s
    hk1.1 hk1.2 hk2.1 hk2.2 hk3.1 hk3.2
