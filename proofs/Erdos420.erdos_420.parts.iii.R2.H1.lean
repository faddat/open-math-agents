import OMAReductions.R_Erdos420_erdos_420_parts_iii_R2
import Mathlib

/-! Bridge: for `x > 1` and `ε > 0` pick a rational `q = a/b ∈ (max 1 (x - ε/2), x)` and `k` with
`1/(k+1) < ε/2`; the integer core gives `n` with `|F_f(n) - a/b| < ε/2`. -/

namespace E420iiiR2H1

lemma key (A B : ℕ) (c d : ℝ) (hc : 0 < c) (k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hk : 1 / ((k : ℝ) + 1) < ε)
    (hi : ((k : ℝ) + 1) * |c * (A : ℝ) - d * (B : ℝ)| < c * (B : ℝ)) :
    dist ((A : ℝ) / (B : ℝ)) (d / c) < ε := by
  have hx := abs_nonneg (c * (A : ℝ) - d * (B : ℝ))
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcB : 0 < c * (B : ℝ) := lt_of_le_of_lt (mul_nonneg hk0.le hx) hi
  have hB : (0 : ℝ) < B := by
    by_contra h
    push_neg at h
    nlinarith
  rw [Real.dist_eq]
  have e : (A : ℝ) / B - d / c = (c * (A : ℝ) - d * B) / (c * B) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e, abs_div, abs_of_pos hcB, div_lt_iff₀ hcB]
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hk0] at hk
    linarith
  nlinarith [mul_lt_mul_of_pos_left hi hε, mul_nonneg (sub_nonneg.mpr hk'.le) hx]

end E420iiiR2H1

open Filter
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_iii_R2.H1 := by
  intro h f hm hl ht x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx1 : (1 : ℝ) < x := hx
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hx1 (by linarith : x - ε / 2 < x))
  have hq1' : (1 : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq1
  have hq3 : x - ε / 2 < q := lt_of_le_of_lt (le_max_right _ _) hq1
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (show (0 : ℝ) < q by linarith)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = q.num :=
    ⟨q.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0.le)⟩
  have hb : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hab : (q : ℝ) = (a : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, ← ha, Int.cast_natCast]
  have hba : q.den < a := by
    have h1 : (1 : ℝ) < (a : ℝ) / (q.den : ℝ) := hab ▸ hq1'
    rw [one_lt_div hb] at h1
    exact_mod_cast h1
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨n, hn⟩ := h f hm hl ht a q.den k q.den_pos hba
  refine ⟨Erdos420.F f n, ⟨n, rfl⟩, ?_⟩
  set A : ℕ := σ 0 (n + ⌊f n⌋₊).factorial with hA
  set B : ℕ := σ 0 n.factorial with hB
  have h' : ((k : ℝ) + 1) * |(A : ℝ) * (q.den : ℝ) - (a : ℝ) * (B : ℝ)| < (q.den : ℝ) * (B : ℝ) := by
    exact_mod_cast hn
  have hi : ((k : ℝ) + 1) * |(q.den : ℝ) * (A : ℝ) - (a : ℝ) * (B : ℝ)| < (q.den : ℝ) * (B : ℝ) := by
    rw [mul_comm (q.den : ℝ) (A : ℝ)]
    exact h'
  have hkey := E420iiiR2H1.key A B (q.den : ℝ) (a : ℝ) hb k (ε / 2) (half_pos hε) hk hi
  rw [← hab] at hkey
  have hxq : dist x (q : ℝ) < ε / 2 := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hF : Erdos420.F f n = (A : ℝ) / (B : ℝ) := rfl
  calc dist x (Erdos420.F f n) ≤ dist x (q : ℝ) + dist (q : ℝ) (Erdos420.F f n) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        rw [dist_comm (q : ℝ), hF]
        exact add_lt_add hxq hkey
    _ = ε := by ring
