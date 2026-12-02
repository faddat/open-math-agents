import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3
import Mathlib

/-! Bridge: `Nat.log p (n + 1) = L` gives `2 ^ L ≤ n + 1`, so `(L + 1) ^ 2 ≤ 4 (n + 1)`, and
`2 (p - 1) (L + 1) ≤ ε n` once `n ≥ 8 (2 (p - 1)) ^ 2 / ε ^ 2`. -/

namespace A105751H3R3H2

theorem sq_le_pow (L : ℕ) : (L + 1) ^ 2 ≤ 4 * 2 ^ L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    rcases Nat.lt_or_ge L 2 with h | h
    · interval_cases L <;> norm_num
    · rw [show 2 ^ (L + 1) = 2 * 2 ^ L by ring]; nlinarith

theorem bridge (p : ℕ) (hp : 2 ≤ p) (ε : ℚ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((n : ℚ) + 2 * ((p - 1 : ℚ) * ((Nat.log p (n + 1) : ℚ) + 1))) / (n : ℚ) ≤ 1 + ε := by
  set c : ℚ := 2 * (p - 1 : ℚ) with hc
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  rw [Filter.eventually_atTop]
  refine ⟨⌈8 * c ^ 2 / ε ^ 2⌉₊ + 1, fun n hn => ?_⟩
  set L := Nat.log p (n + 1) with hL
  have hpow : 2 ^ L ≤ n + 1 :=
    (Nat.pow_le_pow_left hp L).trans (Nat.pow_log_le_self p (by omega))
  have hsq : ((L : ℚ) + 1) ^ 2 ≤ 4 * ((n : ℚ) + 1) := by
    have h1 := sq_le_pow L
    have h2 : (L + 1) ^ 2 ≤ 4 * (n + 1) := h1.trans (by omega)
    exact_mod_cast h2
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : (0 : ℚ) < n := by linarith
  have hnN : 8 * c ^ 2 / ε ^ 2 ≤ n := by
    have := Nat.le_ceil (8 * c ^ 2 / ε ^ 2)
    have h2 : ((⌈8 * c ^ 2 / ε ^ 2⌉₊ : ℕ) : ℚ) ≤ n := by exact_mod_cast (show ⌈8 * c ^ 2 / ε ^ 2⌉₊ ≤ n by omega)
    linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have hnN' : 8 * c ^ 2 ≤ ε ^ 2 * n := by
    rw [div_le_iff₀ hε2] at hnN; linarith
  have hL0 : (0 : ℚ) ≤ (L : ℚ) + 1 := by positivity
  have key : c * ((L : ℚ) + 1) ≤ ε * n := by
    have hsq2 : (c * ((L : ℚ) + 1)) ^ 2 ≤ (ε * n) ^ 2 := by
      have e1 : (c * ((L : ℚ) + 1)) ^ 2 = c ^ 2 * ((L : ℚ) + 1) ^ 2 := by ring
      have e2 : c ^ 2 * ((L : ℚ) + 1) ^ 2 ≤ c ^ 2 * (4 * ((n : ℚ) + 1)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have e3 : c ^ 2 * (4 * ((n : ℚ) + 1)) ≤ 8 * c ^ 2 * n := by nlinarith
      have e4 : 8 * c ^ 2 * n ≤ (ε * n) ^ 2 := by
        have : 8 * c ^ 2 * n ≤ ε ^ 2 * n * n := mul_le_mul_of_nonneg_right hnN' hnpos.le
        nlinarith
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hsq2
  rw [div_le_iff₀ hnpos]
  rw [hc] at key
  nlinarith

end A105751H3R3H2

theorem OMA.solution : OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3.H2 := by
  intro p hp _ ε hε
  exact A105751H3R3H2.bridge p hp.two_le ε hε
