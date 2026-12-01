import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R3
import Mathlib

/-!
# Proof of `Erdos1013.erdos_1013.parts.ii.R3.H1`

Bridge: `(k+1)|h(j+1) - h(j)| < h(j)` gives `h(j) > 0` and
`|h(j+1)/h(j) - 1| = |h(j+1) - h(j)| / h(j) < 1/(k+1)`, for every `k`.
-/

namespace OMA.E1013R3H1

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

end OMA.E1013R3H1

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R3.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun j hj => ?_⟩
  have h2 := (Int.cast_lt (R := ℝ)).mpr (hN j hj)
  push_cast at h2
  have := OMA.E1013R3H1.key (Erdos1013.h3 (j + 1)) (Erdos1013.h3 j) 1 1 (by norm_num) k ε hε hk
    (by simpa using h2)
  simpa using this
