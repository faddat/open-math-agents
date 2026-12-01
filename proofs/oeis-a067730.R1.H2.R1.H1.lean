import OMAReductions.R_oeis_a067730_R1_H2_R1
import Mathlib

open ArithmeticFunction Finset OMA.OddSigmaHelpers

theorem OMA.solution : OMA.R_oeis_a067730_R1_H2_R1.H1 := by
  intro m k hm hcard
  beta_reduce
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  set T : Finset ℕ := {3, 5, 7, 11, 13, 17, 19} with hTdef
  set hf : ℕ → ℚ := fun p => (22 * (p : ℚ)) / (23 * ((p : ℚ) - 1)) with hfdef
  have h := sigma_upper hm0 (fun p => (23 / 22 : ℚ) * (if p ∈ T then hf p else 1)) (by
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have divides := Nat.dvd_of_mem_primeFactors hp
    by_cases hT : p ∈ T
    · have hc : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
        simpa [hTdef] using hT
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [hTdef, hfdef]
    · have big : 23 ≤ p := by
        by_contra hlt
        push Not at hlt
        obtain ⟨t, ht⟩ := hm
        interval_cases p <;> first | omega | (simp [hTdef] at hT; done) | (norm_num at prime; done)
      have hp23 : (23 : ℚ) ≤ p := by exact_mod_cast big
      simp only [if_neg hT, mul_one]
      constructor <;> linarith)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem] at h
  have hc := pow_le_pow_right₀ (show (1 : ℚ) ≤ 23 / 22 by norm_num) hcard
  have hnn : 0 ≤ ∏ p ∈ m.primeFactors ∩ T, hf p := by
    apply Finset.prod_nonneg
    intro p hp
    have hpT : p ∈ T := (Finset.mem_inter.1 hp).2
    have hc : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
      simpa [hTdef] using hpT
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [hfdef]
  have hmq : (0 : ℚ) ≤ m := Nat.cast_nonneg _
  calc (sigma 1 m : ℚ) ≤ ((23 / 22 : ℚ) ^ m.primeFactors.card * ∏ p ∈ m.primeFactors ∩ T, hf p) * m := h
    _ ≤ (m : ℚ) * (23 / 22 : ℚ) ^ k * ∏ p ∈ m.primeFactors ∩ T, hf p := by
      have := mul_le_mul_of_nonneg_right hc (mul_nonneg hnn hmq)
      nlinarith
