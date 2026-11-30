import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R5.H3.R2.H1.R2.H1
-- Proof: each factor (1 + p^e) / p^e is at most 1 + 1/p^2; the primes lie among the odd numbers 2k+1, and the product
-- of 1 + 1/(2k+1)^2 over 1 <= k <= K telescopes below 4/3 * (1 - 1/(4(K+1))) < 25/18.

namespace OMA.Step_Erdos1052_R2_H1

open Finset

theorem oddProdBound (K : ℕ) :
    ∏ k ∈ Ioc 0 K, (1 + 1 / ((2 * k + 1 : ℕ) : ℚ) ^ 2) ≤ 4 / 3 * (1 - 1 / (4 * ((K : ℚ) + 1))) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [prod_Ioc_succ_top (Nat.zero_le K)]
    have hpos : 0 ≤ 1 + 1 / ((2 * (K + 1) + 1 : ℕ) : ℚ) ^ 2 := by positivity
    calc (∏ k ∈ Ioc 0 K, (1 + 1 / ((2 * k + 1 : ℕ) : ℚ) ^ 2)) *
          (1 + 1 / ((2 * (K + 1) + 1 : ℕ) : ℚ) ^ 2)
        ≤ 4 / 3 * (1 - 1 / (4 * ((K : ℚ) + 1))) * (1 + 1 / ((2 * (K + 1) + 1 : ℕ) : ℚ) ^ 2) :=
          mul_le_mul_of_nonneg_right ih hpos
      _ ≤ 4 / 3 * (1 - 1 / (4 * (((K + 1 : ℕ) : ℚ) + 1))) := by
          push_cast
          have hK : (0 : ℚ) ≤ K := Nat.cast_nonneg K
          rw [← sub_nonneg]
          have e : 4 / 3 * (1 - 1 / (4 * ((K : ℚ) + 1 + 1))) -
              4 / 3 * (1 - 1 / (4 * ((K : ℚ) + 1))) * (1 + 1 / (2 * ((K : ℚ) + 1) + 1) ^ 2) =
              4 / 3 * ((2 * (K : ℚ) + 6) / (2 * (2 * K + 4) * (2 * K + 2) * (2 * K + 3) ^ 2)) := by
            field_simp
            ring
          rw [e]
          positivity

theorem stepH1 (P : Finset ℕ) (e : ℕ → ℕ) (h : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ 2 ≤ e p) :
    18 * (∏ p ∈ P, (1 + p ^ e p)) ≤ 25 * ∏ p ∈ P, p ^ e p := by
  classical
  set K := P.sup id
  have hsub : P ⊆ (Ioc 0 K).image (fun k => 2 * k + 1) := by
    intro p hp
    obtain ⟨hpr, h3, -⟩ := h p hp
    have hodd : Odd p := hpr.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := hodd
    have hpK : p ≤ K := le_sup (f := id) hp
    rw [mem_image]
    exact ⟨k, mem_Ioc.2 ⟨by omega, by omega⟩, hk.symm⟩
  have hfac : ∀ p ∈ P, ((1 + p ^ e p : ℕ) : ℚ) = ((p ^ e p : ℕ) : ℚ) * (1 + 1 / ((p : ℚ) ^ e p)) := by
    intro p hp
    have : (p : ℚ) ≠ 0 := by have := (h p hp).2.1; positivity
    push_cast
    field_simp
    ring
  have hcmp : ∀ p ∈ P, 1 + 1 / ((p : ℚ) ^ e p) ≤ 1 + 1 / ((p : ℚ) ^ 2) := by
    intro p hp
    obtain ⟨-, h3, he⟩ := h p hp
    have h1 : (1 : ℚ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    have : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ e p := pow_le_pow_right₀ h1 he
    gcongr
  have hmain : ∏ p ∈ P, (1 + 1 / ((p : ℚ) ^ e p)) ≤ 4 / 3 := by
    calc ∏ p ∈ P, (1 + 1 / ((p : ℚ) ^ e p)) ≤ ∏ p ∈ P, (1 + 1 / ((p : ℚ) ^ 2)) :=
          prod_le_prod (fun p _ => by positivity) hcmp
      _ ≤ ∏ p ∈ (Ioc 0 K).image (fun k : ℕ => 2 * k + 1), (1 + 1 / ((p : ℚ) ^ 2)) :=
          by
            have hone : ∀ p ∈ (Ioc 0 K).image (fun k : ℕ => 2 * k + 1), (1 : ℚ) ≤ 1 + 1 / ((p : ℚ) ^ 2) := by
              intro p _
              have : (0 : ℚ) ≤ 1 / (p : ℚ) ^ 2 := by positivity
              linarith
            rw [← prod_sdiff hsub]
            have hP : (0 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / ((p : ℚ) ^ 2)) := by positivity
            have h1 : (1 : ℚ) ≤ ∏ p ∈ (Ioc 0 K).image (fun k : ℕ => 2 * k + 1) \ P, (1 + 1 / ((p : ℚ) ^ 2)) := by
              calc (1 : ℚ) = ∏ p ∈ (Ioc 0 K).image (fun k : ℕ => 2 * k + 1) \ P, (1 : ℚ) := prod_const_one.symm
                _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun p hp => hone p (mem_sdiff.1 hp).1)
            nlinarith
      _ = ∏ k ∈ Ioc 0 K, (1 + 1 / ((2 * k + 1 : ℕ) : ℚ) ^ 2) := by
          rw [prod_image (fun a _ b _ hab => by omega)]
      _ ≤ 4 / 3 * (1 - 1 / (4 * ((K : ℚ) + 1))) := oddProdBound K
      _ ≤ 4 / 3 := by
          have : (0 : ℚ) ≤ 1 / (4 * ((K : ℚ) + 1)) := by positivity
          linarith
  have hQ : ((18 * (∏ p ∈ P, (1 + p ^ e p)) : ℕ) : ℚ) ≤ ((25 * ∏ p ∈ P, p ^ e p : ℕ) : ℚ) := by
    push_cast
    rw [prod_congr rfl (fun p hp => by have := hfac p hp; push_cast at this; exact this), prod_mul_distrib]
    have hY : (0 : ℚ) ≤ ∏ p ∈ P, ((p : ℚ) ^ e p) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hmain hY]
  exact_mod_cast hQ

end OMA.Step_Erdos1052_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H1_R2.H1 :=
  fun P e h => OMA.Step_Erdos1052_R2_H1.stepH1 P e h
