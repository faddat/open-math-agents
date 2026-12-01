import OMAReductions.R_Erdos1074_erdos_1074_parts_i_R2
import Mathlib

open Filter
open scoped Topology

namespace R2H1Aux1074

lemma ncard_Iio_eq (b : ℕ) : ((Set.univ : Set ℕ) ∩ Set.Iio b).ncard = b := by
  have h : ((Set.univ : Set ℕ) ∩ Set.Iio b) = ((Finset.range b : Finset ℕ) : Set ℕ) := by
    ext y
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_range]

end R2H1Aux1074

open R2H1Aux1074 in
theorem OMA.solution : OMA.R_Erdos1074_erdos_1074_parts_i_R2.H1 := by
  unfold OMA.R_Erdos1074_erdos_1074_parts_i_R2.H1
  intro h
  set S := Erdos1074.EHSNumbers
  set A : ℕ → ℕ := fun n => (S ∩ Set.Iio n).ncard with hAdef
  set u : ℕ → ℝ := fun n => (A n : ℝ) / n with hudef
  have hc : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    have hM0' : (0 : ℝ) < M := lt_trans (by positivity) hM
    have hM0 : 0 < M := by exact_mod_cast hM0'
    obtain ⟨N, hN0, hN⟩ := h M hM0
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have hR : (M : ℝ) * |(A N : ℝ) * n - (A n : ℝ) * N| ≤ (N : ℝ) * n := by
      have h2 : ((M : ℤ) * |((A N : ℕ) : ℤ) * n - ((A n : ℕ) : ℤ) * N| : ℤ) ≤ (N : ℤ) * n := h1
      have h3 := (Int.cast_le (R := ℝ)).mpr h2
      push_cast at h3
      exact h3
    rw [Real.dist_eq]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hN0 hn)
    have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
    have e : u n - u N = ((A n : ℝ) * N - (A N : ℝ) * n) / (n * N) := by
      simp only [hudef]; field_simp
    rw [e, abs_div, abs_of_pos (show (0:ℝ) < n * N by positivity), div_lt_iff₀ (by positivity)]
    rw [abs_sub_comm]
    have hMε : 1 < ε * M := by
      rw [div_lt_iff₀ hε] at hM; linarith
    set X := |(A N : ℝ) * n - (A n : ℝ) * N|
    have hX : 0 ≤ X := abs_nonneg _
    rcases hX.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · nlinarith [mul_pos hn0 hN0']
  obtain ⟨c, hc'⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨c, ?_⟩
  have hpd : ∀ b : ℕ, S.partialDensity Set.univ b = u b := by
    intro b
    show (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / (((Set.univ ∩ Set.Iio b).ncard : ℕ) : ℝ) = _
    rw [ncard_Iio_eq, Set.inter_univ]
  unfold Set.HasDensity
  simp only [hpd]
  exact hc'
