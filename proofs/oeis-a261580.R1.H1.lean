import OMAReductions.R_oeis_a261580_R1
import Mathlib

/-!
# Proof of `oeis-a261580.R1.H1`

Bridge: from `(k+1)|24 E - 7 P| < 24 P` we get `P > 0` and
`|E/P - 7/24| = |24 E - 7 P| / (24 P) < 1/(k+1)`, for every `k`.
-/

namespace OMA.A261580R1H1

lemma key (E P k : ℕ) (ε : ℝ) (hε : 0 < ε) (hk : 1 / ((k : ℝ) + 1) < ε)
    (hi : ((k : ℤ) + 1) * |24 * ((E : ℕ) : ℤ) - 7 * ((P : ℕ) : ℤ)| < 24 * ((P : ℕ) : ℤ)) :
    dist ((E : ℝ) / (P : ℝ)) (7 / 24) < ε := by
  have hPpos : (0 : ℤ) < (P : ℤ) := by
    have h0 := abs_nonneg (24 * ((E : ℕ) : ℤ) - 7 * ((P : ℕ) : ℤ))
    have hk0 : (0 : ℤ) ≤ (k : ℤ) + 1 := by positivity
    nlinarith [mul_nonneg hk0 h0]
  have hP : (0 : ℝ) < P := by exact_mod_cast hPpos
  have hr : ((k : ℝ) + 1) * |24 * (E : ℝ) - 7 * (P : ℝ)| < 24 * (P : ℝ) := by
    have h2 := (Int.cast_lt (R := ℝ)).mpr hi
    push_cast at h2
    exact h2
  rw [Real.dist_eq]
  have e : (E : ℝ) / P - 7 / 24 = (24 * (E : ℝ) - 7 * P) / (24 * P) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 24 * P), div_lt_iff₀ (by positivity)]
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ (by positivity)] at hk
    linarith
  have hx := abs_nonneg (24 * (E : ℝ) - 7 * P)
  nlinarith [mul_lt_mul_of_pos_left hr hε, mul_nonneg (sub_nonneg.mpr hk'.le) hx]

end OMA.A261580R1H1

theorem OMA.solution : OMA.R_oeis_a261580_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun x hx => OMA.A261580R1H1.key _ _ k ε hε hk (hN x hx)⟩
