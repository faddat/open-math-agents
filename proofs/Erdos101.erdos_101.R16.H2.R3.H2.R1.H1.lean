import OMAReductions.R_Erdos101_erdos_101_R16_H2_R3_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R16.H2.R3.H2.R1.H1: collinearity in the plane via the orientation determinant.

/-!
A set of points in the plane is collinear exactly when every orientation determinant of three of
its points vanishes. Forward: write every point as `a + r v`. Backward: take `b ≠ a` in the set and
solve for the coefficient of `b - a` using a nonzero coordinate.
-/

open EuclideanGeometry
open scoped Classical

namespace E101R16Step

theorem key (A : Set ℝ²) : Collinear ℝ A ↔ ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  constructor
  · intro h a ha b hb c hc
    rw [collinear_iff_of_mem ha] at h
    obtain ⟨v, hv⟩ := h
    obtain ⟨r, hr⟩ := hv b hb
    obtain ⟨s, hs⟩ := hv c hc
    rw [hr, hs]
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro h
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact collinear_empty ℝ _
    by_cases hall : ∀ b ∈ A, b = a
    · exact (collinear_singleton ℝ a).subset (fun x hx => by simp [hall x hx])
    push Not at hall
    obtain ⟨b, hb, hba⟩ := hall
    rw [collinear_iff_of_mem ha]
    refine ⟨b - a, fun c hc => ?_⟩
    have hd := h a ha b hb c hc
    by_cases h0 : b 0 = a 0
    · have h1 : b 1 ≠ a 1 := by
        intro h1
        apply hba
        ext i
        fin_cases i
        · exact h0
        · exact h1
      have h1' : b 1 - a 1 ≠ 0 := sub_ne_zero.mpr h1
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      rw [h0, sub_self, zero_mul, zero_sub, neg_eq_zero] at hd
      ext i
      fin_cases i
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        simp only [Fin.zero_eta, Fin.isValue]
        rw [h0, sub_self, mul_zero, zero_add]
        have : c 0 - a 0 = 0 := by
          rcases mul_eq_zero.mp hd with h | h
          · exact absurd h h1'
          · exact h
        linarith
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        simp only [Fin.mk_one, Fin.isValue]
        field_simp
        ring
    · have h0' : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr h0
      refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        simp only [Fin.zero_eta, Fin.isValue]
        field_simp
        ring
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        simp only [Fin.mk_one, Fin.isValue]
        field_simp
        linarith

end E101R16Step

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16_H2_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R16_H2_R3_H2_R1.H1
  intro S
  constructor
  · intro hS G hGS hG hdet
    apply hS (G : Set ℝ²) (by exact_mod_cast hGS) G.finite_toSet
      (by rw [Set.ncard_coe_finset]; exact hG)
    exact (E101R16Step.key _).mpr (fun a ha b hb c hc => hdet a ha b hb c hc)
  · intro h A hAS hAf hA hcol
    apply h hAf.toFinset (fun x hx => by
        rw [Set.Finite.mem_toFinset] at hx; exact_mod_cast hAS hx)
      (by rw [← Set.ncard_eq_toFinset_card A hAf]; exact hA)
    intro a ha b hb c hc
    rw [Set.Finite.mem_toFinset] at ha hb hc
    exact (E101R16Step.key A).mp hcol a ha b hb c hc
