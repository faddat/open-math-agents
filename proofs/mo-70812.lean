import OMAStatements.S_mo_70812
import Mathlib

private theorem rangeSum (K : ℕ) (g : ℕ → ENNReal) :
    ∑ μ ∈ Finset.range K, g μ = ∑' μ : ℕ, if μ < K then g μ else 0 := by
  rw [sum_eq_tsum_indicator]
  congr 1; ext μ
  simp [Set.indicator_apply]

theorem OMA.solution : type_of% @OMA.S_mo_70812.main := by
  intro f
  simp only [rangeSum]
  rw [show (∑' n : ℕ, ∑' m : ℕ, ∑' μ : ℕ, if μ < (m + n) / 2 + 1 then
        f n m μ (n + m - 2 * μ) else 0) =
      ∑' p : ℕ × ℕ × ℕ, (if p.2.2 < (p.2.1 + p.1) / 2 + 1 then
        f p.1 p.2.1 p.2.2 (p.1 + p.2.1 - 2 * p.2.2) else 0) by
    rw [ENNReal.tsum_prod']; congr 1; ext n; rw [ENNReal.tsum_prod']]
  rw [show (∑' l : ℕ, ∑' μ : ℕ, ∑' n : ℕ, if n < 2 * μ + l + 1 then
        f n (2 * μ + l - n) μ l else 0) =
      ∑' p : ℕ × ℕ × ℕ, (if p.2.2 < 2 * p.2.1 + p.1 + 1 then
        f p.2.2 (2 * p.2.1 + p.1 - p.2.2) p.2.1 p.1 else 0) by
    rw [ENNReal.tsum_prod']; congr 1; ext n; rw [ENNReal.tsum_prod']]
  refine tsum_eq_tsum_of_ne_zero_bij
    (fun x => (x.1.2.2, 2 * x.1.2.1 + x.1.1 - x.1.2.2, x.1.2.1)) ?_ ?_ ?_
  · rintro ⟨⟨l, μ, n⟩, hx⟩ ⟨⟨l', μ', n'⟩, hx'⟩ h
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hx hx'
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have : l = l' := by omega
    subst h1 h3 this
    rfl
  · rintro ⟨n, m, μ⟩ hp
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp
    obtain ⟨hlt, hne⟩ := hp
    refine ⟨⟨(n + m - 2 * μ, μ, n), ?_⟩, ?_⟩
    · simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp]
      refine ⟨by omega, ?_⟩
      rwa [show 2 * μ + (n + m - 2 * μ) - n = m by omega]
    · show (n, 2 * μ + (n + m - 2 * μ) - n, μ) = (n, m, μ)
      rw [show 2 * μ + (n + m - 2 * μ) - n = m by omega]
  · rintro ⟨⟨l, μ, n⟩, hx⟩
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hx
    obtain ⟨hlt, -⟩ := hx
    simp only
    rw [if_pos (by omega), if_pos hlt, show n + (2 * μ + l - n) - 2 * μ = l by omega]
