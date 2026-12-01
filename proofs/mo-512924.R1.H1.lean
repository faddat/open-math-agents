import OMAReductions.R_mo_512924_R1
import Mathlib

/-! Dividing the exact bound `p * null(G) ≤ (p - 1) n + 2` by `p n` gives
`null(G) / n ≤ 1 - 1/p + 2/(p n)`, and `2/(p n) < ε` once `n > 2/(p ε)`. -/

open Filter

theorem OMA.solution : OMA.R_mo_512924_R1.H1 := by
  intro h p hp
  obtain ⟨hex, hK, hB⟩ := h p
  refine ⟨hex, ?_, hK, hB⟩
  intro ε hε
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hp0 : (0 : ℝ) < p := by linarith
  have hpe : 0 < (p : ℝ) * ε := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ((p : ℝ) * ε))
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn G hG
  have hb := hex G hG
  simp only [Fintype.card_fin] at hb
  have hb' : (p : ℝ) * (OMA.S_mo_512924.nullity p G : ℝ) ≤ ((p : ℝ) - 1) * n + 2 := by
    have h1 : ((p * OMA.S_mo_512924.nullity p G : ℕ) : ℝ) ≤ (((p - 1) * n + 2 : ℕ) : ℝ) := by
      exact_mod_cast hb
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at h1
    linarith
  have hnR : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hN' : 2 < (N : ℝ) * ((p : ℝ) * ε) := by
    rw [div_lt_iff₀ hpe] at hN
    exact hN
  have h2 : 2 < (p : ℝ) * ε * n := by
    nlinarith [mul_le_mul_of_nonneg_left hnR hpe.le]
  have hn0 : (0 : ℝ) < n := by linarith
  rw [div_le_iff₀ hn0]
  have key : (p : ℝ) * (OMA.S_mo_512924.nullity p G : ℝ) ≤ p * ((1 - 1 / p + ε) * n) := by
    have e : (p : ℝ) * ((1 - 1 / p + ε) * n) = (p - 1) * n + p * ε * n := by
      field_simp
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key hp0
