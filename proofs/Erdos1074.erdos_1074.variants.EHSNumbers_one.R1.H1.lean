import OMAReductions.R_Erdos1074_erdos_1074_variants_EHSNumbers_one_R1
import Mathlib

/-! Bridge: `M n ≤ M #(S ∩ [0,n)) + n` for all large `n` and every `M` gives natural density `1`. -/

namespace OMA.Erdos1074EHS1R1H1

theorem ncard_Iio_nat (n : ℕ) : (Set.univ ∩ Set.Iio n : Set ℕ).ncard = n := by
  rw [Set.univ_inter, show (Set.Iio n : Set ℕ) = ((Finset.range n : Finset ℕ) : Set ℕ) by
    ext x; simp, Set.ncard_coe_finset, Finset.card_range]

theorem density_one (S : Set ℕ)
    (h : ∀ M : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, M * n ≤ M * (S ∩ Set.Iio n).ncard + n) :
    Filter.Tendsto (fun b : ℕ => (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) /
      ((Set.univ ∩ Set.Iio b : Set ℕ).ncard : ℝ)) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h (k + 1)
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hb := hN₀ n (le_of_max_le_left hn)
  rw [ncard_Iio_nat, Set.inter_univ]
  set c := (S ∩ Set.Iio n).ncard with hc
  have hcn : c ≤ n := by
    have := Set.ncard_le_ncard (Set.inter_subset_right (s := S) (t := Set.Iio n))
      (Set.finite_Iio n)
    rw [← Set.univ_inter (Set.Iio n), ncard_Iio_nat] at this
    simpa [hc] using this
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hcnR : (c : ℝ) ≤ n := by exact_mod_cast hcn
  have hbR : ((k : ℝ) + 1) * n ≤ ((k : ℝ) + 1) * c + n := by exact_mod_cast hb
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by
    rw [sub_nonneg, div_le_one hnR]; exact hcnR)]
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have h1 : 1 - (c : ℝ) / n = (n - c) / n := by field_simp
  rw [h1, div_lt_iff₀ hnR]
  have h2 : ((n : ℝ) - c) ≤ n / (k + 1) := by
    rw [le_div_iff₀ hk1]; nlinarith
  calc ((n : ℝ) - c) ≤ n / (k + 1) := h2
    _ = 1 / ((k : ℝ) + 1) * n := by ring
    _ < ε * n := mul_lt_mul_of_pos_right hk hnR

end OMA.Erdos1074EHS1R1H1

theorem OMA.solution : OMA.R_Erdos1074_erdos_1074_variants_EHSNumbers_one_R1.H1 := by
  intro h
  exact OMA.Erdos1074EHS1R1H1.density_one _ h
