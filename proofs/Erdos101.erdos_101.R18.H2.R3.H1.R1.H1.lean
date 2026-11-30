import OMAReductions.R_Erdos101_erdos_101_R18_H2_R3_H1_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R18.H2.R3.H1.R1.H1`

A set in the plane is collinear iff every triple of its points has zero orientation determinant;
finite subsets of `S` with five elements correspond to five-element finsets contained in `S`.
-/

namespace E101Det

lemma eq_of_coords {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i; fin_cases i <;> simp [h0, h1]

lemma collinear_iff_det (G : Set (EuclideanSpace ℝ (Fin 2))) :
    Collinear ℝ G ↔ ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  constructor
  · intro hcol a ha b hb c hc
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem ha).mp hcol
    obtain ⟨r, rfl⟩ := hv b hb
    obtain ⟨s, rfl⟩ := hv c hc
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro h
    rcases G.eq_empty_or_nonempty with he | ⟨a, ha⟩
    · rw [he]; exact collinear_empty ℝ _
    rw [collinear_iff_of_mem ha]
    by_cases hall : ∀ p ∈ G, p = a
    · exact ⟨0, fun p hp => ⟨0, by rw [hall p hp]; simp⟩⟩
    · simp only [not_forall] at hall
      obtain ⟨b, hb, hba⟩ := hall
      refine ⟨b - a, fun p hp => ?_⟩
      have d := h a ha b hb p hp
      by_cases h0 : b 0 = a 0
      · have h1 : b 1 ≠ a 1 := fun h1 => hba (eq_of_coords h0 h1)
        have hne : b 1 - a 1 ≠ 0 := sub_ne_zero.mpr h1
        refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
        apply eq_of_coords
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          rw [h0] at d ⊢
          have : (b 1 - a 1) * (p 0 - a 0) = 0 := by linarith
          rcases mul_eq_zero.mp this with h' | h'
          · exact absurd h' hne
          · simp; linarith
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp
          ring
      · have hne : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr h0
        refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
        apply eq_of_coords
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp
          ring
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp
          linarith

end E101Det

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R18_H2_R3_H1_R1.H1 := by
  intro S
  constructor
  · intro hS G hGS hG hdet
    apply hS (G : Set (EuclideanSpace ℝ (Fin 2))) (Finset.coe_subset.mpr hGS) G.finite_toSet
      (by rw [Set.ncard_coe_finset]; exact hG)
    exact (E101Det.collinear_iff_det _).mpr (fun a ha b hb c hc => hdet a ha b hb c hc)
  · intro h A hAS hAfin hAcard hcol
    apply h hAfin.toFinset
      (by intro x hx; exact hAS ((Set.Finite.mem_toFinset hAfin).mp hx))
      (by rw [← Set.ncard_eq_toFinset_card A hAfin]; exact hAcard)
    intro a ha b hb c hc
    rw [Set.Finite.mem_toFinset] at ha hb hc
    exact (E101Det.collinear_iff_det A).mp hcol a ha b hb c hc
