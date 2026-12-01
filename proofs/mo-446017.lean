import OMAStatements.S_mo_446017
import Mathlib

open Filter Topology

namespace OMA.mo446017

noncomputable def seq (K t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -t
  | (n + 2) => (K * seq K t n - 2 * seq K t (n + 1)) / (((n : ℝ) + 3) * (n + 2))

lemma seq_rec (K t : ℝ) (n : ℕ) :
    ((n : ℝ) + 3) * (n + 2) * seq K t (n + 2) + 2 * seq K t (n + 1) = K * seq K t n := by
  rw [seq]
  have : ((n : ℝ) + 3) * (n + 2) ≠ 0 := by positivity
  field_simp
  ring

lemma seq_sign (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t) (n : ℕ) :
    0 < (-1 : ℝ) ^ n * seq K t n ∧ 0 < (-1 : ℝ) ^ (n + 1) * seq K t (n + 1) := by
  induction n with
  | zero => simp [seq, ht]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [show n + 1 + 1 = n + 2 by ring, seq]
    have hpos : (0 : ℝ) < ((n : ℝ) + 3) * (n + 2) := by positivity
    have : (-1 : ℝ) ^ (n + 2) * ((K * seq K t n - 2 * seq K t (n + 1)) /
        (((n : ℝ) + 3) * (n + 2))) =
        (K * ((-1 : ℝ) ^ n * seq K t n) + 2 * ((-1 : ℝ) ^ (n + 1) * seq K t (n + 1))) /
        (((n : ℝ) + 3) * (n + 2)) := by
      rw [pow_succ, pow_succ]
      ring
    rw [this]
    apply div_pos _ hpos
    have := ih.1
    have := ih.2
    positivity

lemma seq_abs (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t) (n : ℕ) :
    |seq K t n| = (-1 : ℝ) ^ n * seq K t n := by
  have h := (seq_sign K t hK ht n).1
  rcases neg_one_pow_eq_or ℝ n with h1 | h1
  · rw [h1] at h ⊢; rw [one_mul] at h ⊢; exact abs_of_pos h
  · rw [h1] at h ⊢; rw [neg_one_mul] at h ⊢; exact abs_of_neg (by linarith)

lemma seq_bound (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t) (n : ℕ) :
    |seq K t n| ≤ (K + 2 * t + 2) ^ n / ((n + 1).factorial : ℝ) ∧
    |seq K t (n + 1)| ≤ (K + 2 * t + 2) ^ (n + 1) / ((n + 1 + 1).factorial : ℝ) := by
  set M := K + 2 * t + 2 with hM
  have hM2 : 2 ≤ M := by linarith
  induction n with
  | zero =>
    refine ⟨by simp [seq], ?_⟩
    simp [seq, abs_of_pos ht, Nat.factorial]
    linarith
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hrec := seq_rec K t n
    have hs0 := seq_abs K t hK ht n
    have hs1 := seq_abs K t hK ht (n + 1)
    have hs2 := seq_abs K t hK ht (n + 2)
    have hpos : (0 : ℝ) < ((n : ℝ) + 3) * (n + 2) := by positivity
    -- |a (n+2)| = (K |a n| + 2 |a (n+1)|) / ((n+3)(n+2))
    have habs : |seq K t (n + 2)| = (K * |seq K t n| + 2 * |seq K t (n + 1)|) /
        (((n : ℝ) + 3) * (n + 2)) := by
      rw [eq_div_iff hpos.ne', hs0, hs1, hs2]
      have : (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n := by rw [pow_add]; norm_num
      have h' : (-1 : ℝ) ^ (n + 1) = -(-1 : ℝ) ^ n := by rw [pow_succ]; ring
      rw [this, h']
      linear_combination ((-1 : ℝ) ^ n) * hrec
    rw [show n + 1 + 1 = n + 2 by ring, habs]
    have hf1 : ((n + 2).factorial : ℝ) = (n + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf2 : ((n + 2 + 1).factorial : ℝ) = (n + 3) * (n + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have b0 := ih.1
    have b1 := ih.2
    rw [show n + 1 + 1 = n + 2 by ring, hf1] at b1
    rw [show n + 1 + 1 = n + 2 by ring, hf2]
    have hF : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    have hMn : 0 < M ^ n := by positivity
    rw [div_le_div_iff₀ hpos (by positivity)]
    rw [le_div_iff₀ hF] at b0
    rw [le_div_iff₀ (by positivity)] at b1
    -- K|a_n| F ≤ K M^n, 2 |a_{n+1}| F ≤ 2 M^{n+1} / (n+2) ≤ M^{n+1}
    have e1 : K * |seq K t n| * (n + 1).factorial ≤ K * M ^ n := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b0 hK
    have e2 : 2 * |seq K t (n + 1)| * (n + 1).factorial ≤ M ^ (n + 1) := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
      have ha : 0 ≤ |seq K t (n + 1)| * (n + 1).factorial := by positivity
      nlinarith
    have e3 : K * M ^ n + M ^ (n + 1) ≤ M ^ (n + 2) := by
      have h1 : M ^ (n + 2) = M ^ n * (M * M) := by ring
      have h2 : M ^ (n + 1) = M ^ n * M := by ring
      have hq : K + M ≤ M * M := by nlinarith
      have := mul_le_mul_of_nonneg_left hq hMn.le
      rw [h1, h2]
      nlinarith
    nlinarith

end OMA.mo446017

open OMA.mo446017 in
theorem OMA.solution : type_of% @OMA.S_mo_446017.main := by
  intro K t hK ht
  refine ⟨seq K t, rfl, rfl, seq_rec K t, fun n => (seq_sign K t hK ht n).1,
    fun n => (seq_bound K t hK ht n).1, ?_, ?_⟩
  · set M := K + 2 * t + 2 with hM
    have hM0 : 0 < M := by linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop (M / (ε / 2))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim) 1 one_pos
    refine ⟨N + 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hb := (seq_bound K t hK ht n).1
    have hq := hN n (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hq
    have hF : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos _
    have hF1 : (n.factorial : ℝ) ≤ (n + 1).factorial := by
      exact_mod_cast Nat.factorial_le (by omega)
    -- |a n| ≤ (ε/2)^n
    have key : |seq K t n| ≤ (ε / 2) ^ n := by
      have h1 : M ^ n / ((n + 1).factorial : ℝ) ≤ M ^ n / n.factorial :=
        div_le_div_of_nonneg_left (by positivity) hF hF1
      have h2 : M ^ n / n.factorial ≤ (ε / 2) ^ n := by
        rw [div_pow, div_div, div_lt_one (by positivity)] at hq
        rw [div_le_iff₀ hF]
        nlinarith [pow_pos (half_pos hε) n]
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc |seq K t n| ^ ((n : ℝ)⁻¹) ≤ ((ε / 2) ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow (abs_nonneg _) key (by positivity)
      _ = ε / 2 := Real.pow_rpow_inv_natCast (by positivity) (by omega)
      _ < ε := half_lt_self hε
  · simp only [OMA.mo446017.seq]
    have h6 : (((0 : ℕ) : ℝ) + 3) * ((0 : ℕ) + 2) = 6 := by norm_num
    rw [h6, abs_of_neg (by linarith : -t < 0), abs_of_pos (by apply div_pos <;> linarith)]
    field_simp
    ring
