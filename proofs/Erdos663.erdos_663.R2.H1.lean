import OMAReductions.R_Erdos663_erdos_663_R2
import Mathlib

/-!
# Proof of `Erdos663.erdos_663.R2.H1`

Let `q n` be the least prime not dividing `(n+1)⋯(n+k)` and take the error
`max 0 (q n / log n - 1) + 1 / (n + 1)`. It is positive enough for the strict bound at every
`n ≥ 2`, and the fixed-error family bounds it by `1/(j+1) + 1/(n+1)` eventually, for every `j`.
-/

open Filter Asymptotics

namespace OMA.Erdos663R2H1

lemma exists_q (k n : ℕ) : ∃ q : ℕ, q.Prime ∧ ¬ q ∣ ∏ i ∈ Finset.Icc 1 k, (n + i) := by
  have hP : 0 < ∏ i ∈ Finset.Icc 1 k, (n + i) :=
    Finset.prod_pos (fun i hi => by simp at hi; omega)
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (∏ i ∈ Finset.Icc 1 k, (n + i) + 1)
  exact ⟨p, hp2, fun h => by have := Nat.le_of_dvd hP h; omega⟩

noncomputable def qf (k n : ℕ) : ℕ := Nat.find (exists_q k n)

noncomputable def err (k n : ℕ) : ℝ :=
  max 0 ((qf k n : ℝ) / Real.log n - 1) + 1 / ((n : ℝ) + 1)

lemma err_nonneg (k n : ℕ) : 0 ≤ err k n := by
  unfold err
  have := le_max_left (0 : ℝ) ((qf k n : ℝ) / Real.log n - 1)
  positivity

lemma log_pos_of (n : ℕ) (hn : 2 ≤ n) : 0 < Real.log n :=
  Real.log_pos (by exact_mod_cast (show 1 < n by omega))

end OMA.Erdos663R2H1

open OMA.Erdos663R2H1 in
theorem OMA.solution : OMA.R_Erdos663_erdos_663_R2.H1 := by
  intro h k hk
  refine ⟨err k, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨M, hM⟩ := h k hk j
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨max M (max N 2), fun n hn => ?_⟩
    have hnM : M ≤ n := le_trans (le_max_left _ _) hn
    have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hlog := log_pos_of n hn2
    have hMn := hM n hnM
    simp only at hMn
    obtain ⟨q, hq, hqd, -, hqlt⟩ := hMn
    have hle : qf k n ≤ q := Nat.find_min' (exists_q k n) ⟨hq, hqd⟩
    have hleR : (qf k n : ℝ) ≤ q := by exact_mod_cast hle
    have h1 : (qf k n : ℝ) / Real.log n - 1 < 1 / ((j : ℝ) + 1) := by
      rw [div_sub_one hlog.ne', div_lt_iff₀ hlog]
      nlinarith
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnN 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (err_nonneg k n)]
    unfold err
    have : max 0 ((qf k n : ℝ) / Real.log n - 1) < ε / 2 := max_lt (half_pos hε) (by linarith)
    linarith
  · rw [Filter.eventually_atTop]
    refine ⟨2, fun n hn => ?_⟩
    intro P
    have hs := Nat.find_spec (exists_q k n)
    refine ⟨qf k n, hs.1, hs.2, fun p hp hpd => Nat.find_min' (exists_q k n) ⟨hp, hpd⟩, ?_⟩
    have hlog := log_pos_of n hn
    unfold err
    have hm : (qf k n : ℝ) / Real.log n - 1 ≤ max 0 ((qf k n : ℝ) / Real.log n - 1) :=
      le_max_right _ _
    have hx : (qf k n : ℝ) / Real.log n * Real.log n = qf k n := by field_simp
    have hpos : 0 < 1 / ((n : ℝ) + 1) * Real.log n := by positivity
    have := mul_le_mul_of_nonneg_right hm hlog.le
    nlinarith
